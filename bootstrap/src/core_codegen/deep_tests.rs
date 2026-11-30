// Copyright Bret Taylor

use super::*;
use std::{collections::BTreeSet, thread};

fn number(value: u64) -> Expr {
    Expr::new(Ty::Unsigned(8), ExprKind::Number(value))
}

fn body(value: Expr) -> Block {
    Block {
        statements: Vec::new(),
        tail: Some(Box::new(value)),
    }
}

fn function(name: &str, result: Ty, body: Block) -> Function {
    Function {
        name: name.into(),
        representation_scope: None,
        provider_specialization: None,
        parameters: 0,
        locals: Vec::new(),
        mutable_locals: Vec::new(),
        host_io: false,
        reads: Vec::new(),
        has_proof: false,
        proof: Default::default(),
        calls: Vec::new(),
        result,
        borrowed_result: None,
        body,
    }
}

fn program(functions: Vec<Function>) -> Program {
    Program {
        functions,
        entry: Some(0),
        opaque_types: Default::default(),
        resource_types: Default::default(),
        owned_aggregates: Default::default(),
        scalar_value_aggregates: Default::default(),
        flat_scalar_records: Default::default(),
        flat_scalar_variants: Default::default(),
        direct_record_fields: Default::default(),
        payload_free_enums: Default::default(),
        checked_integers: Default::default(),
        buffer_models: Vec::new(),
        proof_lemmas: Vec::new(),
        task_results: Default::default(),
        cancellation_token: None,
        mutex_states: Default::default(),
        mutex_error: None,
        mutex_update: None,
    }
}

fn small_stack(run: impl FnOnce() + Send + 'static) {
    thread::Builder::new()
        .name("deep-native-lowering".into())
        .stack_size(256 * 1024)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn lowers_and_drops_25000_nested_binary_nodes_on_a_small_stack() {
    small_stack(|| {
        const DEPTH: usize = 25_000;
        let mut value = number(0);
        for _ in 0..DEPTH {
            value = Expr::new(
                Ty::Unsigned(8),
                ExprKind::WrappingInteger {
                    op: Binary::Add,
                    left: Box::new(value),
                    right: Box::new(number(1)),
                },
            );
        }
        let program = program(vec![function("main", Ty::Unsigned(8), body(value))]);
        let assembly = generate(&program).unwrap();
        assert_eq!(assembly.matches("    add x0, x9, x0\n").count(), DEPTH);
        assert_eq!(assembly.matches("    and x0, x0, #255\n").count(), DEPTH);
        assert!(assembly.ends_with("    ret\n"));
        // The same small thread stack must also destroy the entire IR.
        drop(program);
    });
}

#[test]
fn lowers_and_drops_12000_nested_if_expressions_on_a_small_stack() {
    small_stack(|| {
        const DEPTH: usize = 12_000;
        let mut value = number(7);
        for _ in 0..DEPTH {
            value = Expr::new(
                Ty::Unsigned(8),
                ExprKind::If {
                    condition: Box::new(Expr::new(Ty::Bool, ExprKind::Number(1))),
                    then_body: body(value),
                    else_body: Some(body(number(9))),
                },
            );
        }
        let program = program(vec![function("main", Ty::Unsigned(8), body(value))]);
        let assembly = generate(&program).unwrap();
        assert_eq!(assembly.matches("    cbnz x0, Ltruss").count(), DEPTH);
        let labels: Vec<_> = assembly
            .lines()
            .filter(|line| line.starts_with("Ltruss") && line.ends_with(':'))
            .collect();
        assert_eq!(labels.len(), 3 * DEPTH + 1);
        assert_eq!(
            labels.iter().copied().collect::<BTreeSet<_>>().len(),
            labels.len()
        );
        let code = crate::asm::assemble(&assembly).unwrap();
        assert!(!code.text.is_empty());
        assert!(code.external_calls.is_empty());
        drop(program);
    });
}

#[test]
fn lowers_and_drops_12000_nested_statement_blocks_on_a_small_stack() {
    small_stack(|| {
        const DEPTH: usize = 12_000;
        let mut block = Block {
            statements: Vec::new(),
            tail: None,
        };
        for _ in 0..DEPTH {
            block = Block {
                statements: vec![Stmt::Eval(Expr::new(
                    Ty::Unit,
                    ExprKind::If {
                        condition: Box::new(Expr::new(Ty::Bool, ExprKind::Number(1))),
                        then_body: block,
                        else_body: None,
                    },
                ))],
                tail: None,
            };
        }
        let program = program(vec![function("main", Ty::Unit, block)]);
        let assembly = generate(&program).unwrap();
        assert_eq!(assembly.matches("    cbnz x0, Ltruss").count(), DEPTH);
        assert!(assembly.contains("    mov w0, #0\n"));
        assert!(
            crate::asm::assemble(&assembly)
                .unwrap()
                .external_calls
                .is_empty()
        );
        drop(program);
    });
}

#[test]
fn schedules_call_arguments_left_to_right_and_preserves_operand_order() {
    let call = |callee| {
        Expr::new(
            Ty::Unsigned(8),
            ExprKind::Call {
                callee: Callee::Function(callee),
                args: Vec::new(),
            },
        )
    };
    let main = function(
        "main",
        Ty::Unsigned(8),
        body(Expr::new(
            Ty::Unsigned(8),
            ExprKind::Call {
                callee: Callee::Function(3),
                args: vec![call(1), call(2)],
            },
        )),
    );
    let mut subtract = function(
        "subtract",
        Ty::Unsigned(8),
        body(Expr::new(
            Ty::Unsigned(8),
            ExprKind::Binary {
                op: Binary::Subtract,
                left: Box::new(Expr::new(Ty::Unsigned(8), ExprKind::Local(0))),
                right: Box::new(Expr::new(Ty::Unsigned(8), ExprKind::Local(1))),
                checked: false,
            },
        )),
    );
    subtract.parameters = 2;
    subtract.locals = vec![Ty::Unsigned(8); 2];
    let program = program(vec![
        main,
        function("left", Ty::Unsigned(8), body(number(19))),
        function("right", Ty::Unsigned(8), body(number(7))),
        subtract,
    ]);
    let assembly = generate(&program).unwrap();
    let left = assembly.find("    bl _truss_function_1\n").unwrap();
    let right = assembly.find("    bl _truss_function_2\n").unwrap();
    let target = assembly.find("    bl _truss_function_3\n").unwrap();
    assert!(left < right && right < target);
    assert!(assembly.contains("    sub x0, x9, x0\n"));
    assert!(
        crate::asm::assemble(&assembly)
            .unwrap()
            .external_calls
            .is_empty()
    );

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT_IMAGE: AtomicUsize = AtomicUsize::new(0);
        let image = std::env::temp_dir().join(format!(
            "truss-native-call-order-{}-{}",
            std::process::id(),
            NEXT_IMAGE.fetch_add(1, Ordering::Relaxed)
        ));
        crate::native::link_assembly(&assembly, &image)
            .unwrap()
            .install(&image)
            .unwrap();
        let status = std::process::Command::new(&image).status().unwrap();
        std::fs::remove_file(image).unwrap();
        assert_eq!(status.code(), Some(12));
    }
    drop(program);
}
