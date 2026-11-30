// Copyright Bret Taylor

//! Exact equality of a restricted, deterministic executable closure.

use std::collections::BTreeSet;

use crate::ir::{Block, Callee, Expr, ExprKind, Program, Stmt, Ty};

pub(crate) fn equal(program: &Program, first: usize, second: usize) -> bool {
    if !super::readonly::deterministic_local_closure(program, first)
        || !super::readonly::deterministic_local_closure(program, second)
    {
        return false;
    }
    let mut pending = vec![(first, second)];
    let mut seen = BTreeSet::new();
    while let Some((left, right)) = pending.pop() {
        if left == right || !seen.insert((left, right)) {
            continue;
        }
        let a = &program.functions[left];
        let b = &program.functions[right];
        if a.parameters != b.parameters
            || a.result != b.result
            || !same_executable_locals(&a.locals, &b.locals)
            || a.reads != b.reads
            || a.proof.writes != b.proof.writes
            || a.borrowed_result != b.borrowed_result
            || !blocks(&a.body, &b.body, &mut pending)
        {
            return false;
        }
    }
    true
}

// A postcondition can introduce a trailing, zero-width result local.
fn same_executable_locals(a: &[Ty], b: &[Ty]) -> bool {
    let common = a.len().min(b.len());
    a[..common] == b[..common]
        && a[common..]
            .iter()
            .chain(&b[common..])
            .all(|&ty| ty == Ty::Unit)
}

fn runtime_instruction(stmt: &&Stmt) -> bool {
    !matches!(
        stmt,
        Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_)
    )
}

fn blocks(a: &Block, b: &Block, calls: &mut Vec<(usize, usize)>) -> bool {
    let mut left = a.statements.iter().filter(runtime_instruction);
    let mut right = b.statements.iter().filter(runtime_instruction);
    loop {
        match (left.next(), right.next()) {
            (Some(left), Some(right)) if statements(left, right, calls) => {}
            (None, None) => break,
            _ => return false,
        }
    }
    match (&a.tail, &b.tail) {
        (Some(left), Some(right)) => expressions(left, right, calls),
        (None, None) => true,
        _ => false,
    }
}

fn statements(a: &Stmt, b: &Stmt, calls: &mut Vec<(usize, usize)>) -> bool {
    match (a, b) {
        (Stmt::Set(a, x), Stmt::Set(b, y)) => a == b && expressions(x, y, calls),
        (Stmt::Eval(a), Stmt::Eval(b)) | (Stmt::Return(a), Stmt::Return(b)) => {
            expressions(a, b, calls)
        }
        (
            Stmt::Store {
                base: a,
                index: i,
                value: x,
            },
            Stmt::Store {
                base: b,
                index: j,
                value: y,
            },
        ) => expressions(a, b, calls) && expressions(i, j, calls) && expressions(x, y, calls),
        (
            Stmt::While {
                condition: a,
                body: x,
                ..
            },
            Stmt::While {
                condition: b,
                body: y,
                ..
            },
        ) => expressions(a, b, calls) && blocks(x, y, calls),
        _ => false,
    }
}

fn arguments(a: &[Expr], b: &[Expr], calls: &mut Vec<(usize, usize)>) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| expressions(a, b, calls))
}

fn expressions(a: &Expr, b: &Expr, calls: &mut Vec<(usize, usize)>) -> bool {
    if a.ty != b.ty || a.borrowed_argument != b.borrowed_argument {
        return false;
    }
    match (&a.kind, &b.kind) {
        (ExprKind::Unit, ExprKind::Unit) => true,
        (ExprKind::Number(a), ExprKind::Number(b)) => a == b,
        (ExprKind::Local(a), ExprKind::Local(b)) => a == b,
        (ExprKind::Array(a), ExprKind::Array(b)) => arguments(a, b, calls),
        (ExprKind::RepeatArray(a), ExprKind::RepeatArray(b))
        | (ExprKind::Borrow(a), ExprKind::Borrow(b))
        | (ExprKind::Len(a), ExprKind::Len(b))
        | (ExprKind::Reinterpret(a), ExprKind::Reinterpret(b)) => expressions(a, b, calls),
        (
            ExprKind::Binary {
                op: a,
                left: x,
                right: y,
                checked: c,
            },
            ExprKind::Binary {
                op: b,
                left: p,
                right: q,
                checked: d,
            },
        ) => a == b && c == d && expressions(x, p, calls) && expressions(y, q, calls),
        (
            ExprKind::WrappingInteger {
                op: a,
                left: x,
                right: y,
            },
            ExprKind::WrappingInteger {
                op: b,
                left: p,
                right: q,
            },
        ) => a == b && expressions(x, p, calls) && expressions(y, q, calls),
        (
            ExprKind::Cast {
                value: a,
                checked: c,
            },
            ExprKind::Cast {
                value: b,
                checked: d,
            },
        ) => c == d && expressions(a, b, calls),
        (
            ExprKind::Subslice {
                base: a,
                start: i,
                end: j,
            },
            ExprKind::Subslice {
                base: b,
                start: k,
                end: l,
            },
        ) => expressions(a, b, calls) && expressions(i, k, calls) && expressions(j, l, calls),
        (
            ExprKind::Index {
                base: a,
                index: i,
                checked: c,
            },
            ExprKind::Index {
                base: b,
                index: j,
                checked: d,
            },
        ) => c == d && expressions(a, b, calls) && expressions(i, j, calls),
        (
            ExprKind::Call {
                callee: Callee::Function(a),
                args: x,
            },
            ExprKind::Call {
                callee: Callee::Function(b),
                args: y,
            },
        ) => {
            calls.push((*a, *b));
            arguments(x, y, calls)
        }
        (
            ExprKind::If {
                condition: a,
                then_body: x,
                else_body: p,
            },
            ExprKind::If {
                condition: b,
                then_body: y,
                else_body: q,
            },
        ) => {
            expressions(a, b, calls)
                && blocks(x, y, calls)
                && match (p, q) {
                    (Some(p), Some(q)) => blocks(p, q, calls),
                    (None, None) => true,
                    _ => false,
                }
        }
        _ => false,
    }
}
