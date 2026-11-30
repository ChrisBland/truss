// Copyright Bret Taylor

//! Project the published ByteOrder stores and independently checked read summaries.

use std::fmt::Write as _;
use std::process::ExitCode;

use truss::digest::sha256;

use crate::{
    core_validate,
    ir::{Binary, Callee, Element, Expr, ExprKind, Function, Program, Stmt, Ty},
    package::{Inputs, TARGET},
    proof::{self, Comparison, Predicate, Term},
    proof_cache::Cache,
};

const MODEL: &str = include_str!("../../../verification/byte-order.model");
const WORD: Ty = Ty::Unsigned(64);
const BYTE: Ty = Ty::Unsigned(8);

type Checked<T> = Result<T, String>;

pub(super) fn execute(inputs: &Inputs) -> Checked<ExitCode> {
    let loaded = inputs.load_checked_lock()?;
    let mut bindings = loaded.bindings.iter().enumerate().filter(|(_, binding)| {
        binding.declaring.is_none()
            && binding.contract.name == "ByteOrder"
            && binding.contract_scope.0 == "truss/encoding/byte-order"
            && binding.contract_scope.1 == "1.0.0"
            && binding.provider_scope.0 == "truss/encoding/byte-order/inline"
            && binding.provider_scope.1 == "1.0.0"
    });
    let (scope, _) = bindings
        .next()
        .ok_or("expected the published ByteOrder 1.0.0 binding")?;
    if bindings.next().is_some() {
        return Err("expected one published ByteOrder 1.0.0 binding".into());
    }
    let program = loaded.elaborate()?;
    core_validate::validate(&program).map_err(|err| format!("invalid typed core: {err}"))?;
    let model = approved_projection(&program, scope)?;
    proof::verify_provider_functions(&program, &mut Cache::default(), |function| {
        function.representation_scope == Some(scope)
    })?;

    println!(
        "verified truss-byte-order-v1 using checked ByteOrder 1.0.0 read summaries and typed stores\n\
         target {TARGET}\n\
         claim signed and unsigned read-after-write at 16, 32, and 64 bits in both endian orders, unchanged output suffix\n\
         source-sha256 {}\nlock-sha256 {}\ncore-model-sha256 {}",
        loaded.source_id,
        loaded.lock_id,
        sha256(model.as_bytes()),
    );
    Ok(ExitCode::SUCCESS)
}

pub(super) fn approved_projection(program: &Program, scope: usize) -> Checked<String> {
    let model = project(program, scope)?;
    if model != MODEL {
        let row = model
            .lines()
            .zip(MODEL.lines())
            .find(|(actual, expected)| actual != expected);
        return Err(row.map_or_else(
            || "ByteOrder typed core differs from the mechanized layout".into(),
            |(actual, _)| {
                format!("ByteOrder typed core differs from the mechanized layout: {actual}")
            },
        ));
    }
    Ok(model)
}

fn project(program: &Program, scope: usize) -> Checked<String> {
    let find = |name: &str| {
        program
            .functions
            .iter()
            .enumerate()
            .find(|(_, function)| {
                function.representation_scope == Some(scope) && function.name == name
            })
            .ok_or_else(|| format!("missing ByteOrder operation {name}"))
    };
    let mut model = String::from("truss-byte-order-v1\n");
    for bits in [16, 32, 64] {
        let width = usize::from(bits / 8);
        for order in ["big", "little"] {
            let (write_id, write) = find(&format!("write_{order}_{bits}"))?;
            let (_, read) = find(&format!("read_{order}_{bits}"))?;
            let (_, write_signed) = find(&format!("write_{order}_int{bits}"))?;
            let (_, read_signed) = find(&format!("read_{order}_int{bits}"))?;
            let stores = stores(write, bits, width).ok_or_else(|| unsupported(write))?;
            let unsigned =
                summary(read, Ty::Unsigned(bits), width).ok_or_else(|| unsupported(read))?;
            let signed = summary(read_signed, Ty::Signed(bits), width)
                .ok_or_else(|| unsupported(read_signed))?;
            let coefficients =
                unsigned_coefficients(unsigned, width).ok_or_else(|| unsupported(read))?;
            let (sign, threshold, modulus) =
                checked_loads(&coefficients, signed).ok_or_else(|| unsupported(read_signed))?;
            if !signed_store(write_signed, write_id, bits, width) {
                return Err(unsupported(write_signed));
            }
            let divisors = stores
                .iter()
                .map(u64::to_string)
                .collect::<Vec<_>>()
                .join(",");
            let coefficients = coefficients
                .iter()
                .map(i128::to_string)
                .collect::<Vec<_>>()
                .join(",");
            writeln!(model, "{bits} {order} store={divisors} load={coefficients} sign={sign}:{threshold}:{modulus}")
                .expect("writing into a String");
        }
    }
    Ok(model)
}

fn unsupported(function: &Function) -> String {
    format!(
        "{} is outside the ByteOrder derivation fragment",
        function.name
    )
}

fn slice(mutable: bool) -> Ty {
    Ty::Slice {
        element: Element::Unsigned(8),
        mutable,
    }
}

fn signature(function: &Function, parameters: &[Ty], result: Ty, width: usize) -> bool {
    function.parameters == parameters.len()
        && function.locals.get(..function.parameters) == Some(parameters)
        && function.result == result
        && function.borrowed_result.is_none()
        && !function.host_io
        && function.has_proof
        && function.proof.terminates
        && function.proof.no_trap
        && matches!(function.proof.requires.as_slice(),
            [Predicate::Compare(Comparison::GreaterEqual, Term::Length(0), Term::Constant(min))]
            if *min == width as i128)
}

fn writer(function: &Function, value: Ty, width: usize) -> bool {
    signature(function, &[slice(true), value], Ty::Unit, width)
        && function.reads.is_empty()
        && function.proof.writes == [0]
        && function.proof.ensures.is_none()
}

fn local(expr: &Expr, id: usize, ty: Ty) -> bool {
    expr.ty == ty && matches!(expr.kind, ExprKind::Local(local) if local == id)
}

fn literal(expr: &Expr, ty: Ty) -> Option<u64> {
    match expr.kind {
        ExprKind::Number(value) if expr.ty == ty => Some(value),
        _ => None,
    }
}

fn stores(function: &Function, bits: u8, width: usize) -> Option<Vec<u64>> {
    let value_type = Ty::Unsigned(bits);
    if !writer(function, value_type, width)
        || !function.calls.is_empty()
        || function.body.tail.is_some()
    {
        return None;
    }
    let (word, stores) = if bits == 64 {
        (1, function.body.statements.as_slice())
    } else {
        let [
            Stmt::Set(
                2,
                Expr {
                    ty: WORD,
                    kind: ExprKind::Cast { value, .. },
                    ..
                },
            ),
            stores @ ..,
        ] = function.body.statements.as_slice()
        else {
            return None;
        };
        if !local(value, 1, value_type) || function.locals.get(2) != Some(&WORD) {
            return None;
        }
        (2, stores)
    };
    if stores.len() != width {
        return None;
    }
    stores
        .iter()
        .enumerate()
        .map(|(at, statement)| {
            let Stmt::Store {
                base,
                index,
                value: byte,
            } = statement
            else {
                return None;
            };
            if !local(base, 0, slice(true)) || literal(index, WORD)? != at as u64 || byte.ty != BYTE
            {
                return None;
            }
            let ExprKind::Cast { value, .. } = &byte.kind else {
                return None;
            };
            let ExprKind::Binary {
                op: Binary::Modulo,
                left,
                right,
                ..
            } = &value.kind
            else {
                return None;
            };
            if value.ty != WORD || literal(right, WORD)? != 256 {
                return None;
            }
            match &left.kind {
                ExprKind::Binary {
                    op: Binary::Divide,
                    left: dividend,
                    right: divisor,
                    ..
                } if left.ty == WORD && local(dividend, word, WORD) => literal(divisor, WORD),
                _ if local(left, word, WORD) => Some(1),
                _ => None,
            }
        })
        .collect()
}

fn signed_store(function: &Function, target: usize, bits: u8, width: usize) -> bool {
    let signed = Ty::Signed(bits);
    if !writer(function, signed, width)
        || function.calls != [target]
        || !function.body.statements.is_empty()
    {
        return false;
    }
    let Some(call) = function.body.tail.as_deref() else {
        return false;
    };
    let ExprKind::Call {
        callee: Callee::Function(callee),
        args,
    } = &call.kind
    else {
        return false;
    };
    let [output, value] = args.as_slice() else {
        return false;
    };
    call.ty == Ty::Unit
        && *callee == target
        && local(output, 0, slice(true))
        && value.ty == Ty::Unsigned(bits)
        && matches!(&value.kind, ExprKind::Reinterpret(input) if local(input, 1, signed))
}

type Summary<'a> = (&'a Predicate, usize);

fn summary(function: &Function, result: Ty, width: usize) -> Option<Summary<'_>> {
    if !signature(function, &[slice(false)], result, width)
        || function.reads != [0]
        || !function.proof.writes.is_empty()
    {
        return None;
    }
    function
        .proof
        .ensures
        .as_ref()
        .map(|(result, predicate)| (predicate, *result))
}

fn load_formula(predicate: &Predicate, result: usize, width: usize) -> Option<(Vec<i128>, i128)> {
    let Predicate::Compare(Comparison::Equal, Term::Local(local), term) = predicate else {
        return None;
    };
    if *local != result {
        return None;
    }
    let mut coefficients = vec![0; width];
    let mut constant = 0;
    accumulate(term, 1, &mut coefficients, &mut constant)?;
    Some((coefficients, constant))
}

fn unsigned_coefficients((predicate, result): Summary<'_>, width: usize) -> Option<Vec<i128>> {
    let (coefficients, constant) = load_formula(predicate, result, width)?;
    (constant == 0).then_some(coefficients)
}

fn checked_loads(
    unsigned: &[i128],
    (signed, signed_result): Summary<'_>,
) -> Option<(i128, i128, i128)> {
    let Predicate::Conditional {
        condition,
        then_predicate,
        else_predicate,
    } = signed
    else {
        return None;
    };
    let Predicate::Compare(
        Comparison::Less,
        Term::Index {
            local: 0,
            index,
            ty: BYTE,
        },
        Term::Constant(threshold),
    ) = condition.as_ref()
    else {
        return None;
    };
    let Term::Constant(sign_index) = index.as_ref() else {
        return None;
    };
    let width = unsigned.len();
    let (positive, zero) = load_formula(then_predicate, signed_result, width)?;
    let (negative, offset) = load_formula(else_predicate, signed_result, width)?;
    if zero != 0 || positive != negative || positive != unsigned {
        return None;
    }
    Some((*sign_index, *threshold, offset.checked_neg()?))
}

fn accumulate(
    term: &Term,
    factor: i128,
    coefficients: &mut [i128],
    constant: &mut i128,
) -> Option<()> {
    match term {
        Term::Constant(value) => *constant = constant.checked_add(factor.checked_mul(*value)?)?,
        Term::Index {
            local: 0,
            index,
            ty: BYTE,
        } => {
            let Term::Constant(index) = index.as_ref() else {
                return None;
            };
            let coefficient = coefficients.get_mut(usize::try_from(*index).ok()?)?;
            *coefficient = coefficient.checked_add(factor)?;
        }
        Term::Add(left, right) => {
            accumulate(left, factor, coefficients, constant)?;
            accumulate(right, factor, coefficients, constant)?;
        }
        Term::Subtract(left, right) => {
            accumulate(left, factor, coefficients, constant)?;
            accumulate(right, factor.checked_neg()?, coefficients, constant)?;
        }
        Term::Multiply(left, right) => {
            let (scale, term) = match (left.as_ref(), right.as_ref()) {
                (Term::Constant(scale), term) | (term, Term::Constant(scale)) => (scale, term),
                _ => return None,
            };
            accumulate(term, factor.checked_mul(*scale)?, coefficients, constant)?;
        }
        _ => return None,
    }
    Some(())
}
