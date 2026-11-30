// Copyright Bret Taylor

//! The reserved inline AArch64 rotate site and its approved source expression.

use crate::ir::{Binary, Expr, ExprKind, Function, Ty};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Literal {
    pub(crate) width: u8,
    pub(crate) amount: u8,
    pub(crate) source: u8,
    pub(crate) destination: u8,
    pub(crate) xor_with: Option<u8>,
}

fn operand_register(register: u8) -> bool {
    matches!(register, 0 | 4..=8 | 11..=17 | 19..=28)
}

// EXTR with identical sources is ROR. An EOR with a ROR operand reserves
// one source-level call immediately before XOR's result becomes available.
pub(crate) fn decode(word: u32) -> Option<Literal> {
    let first = ((word >> 5) & 31) as u8;
    let second = ((word >> 16) & 31) as u8;
    let destination = (word & 31) as u8;
    let (width, xor_with) = match word & 0xffe0_0000 {
        0x1380_0000 if first == second => (32, None),
        0x93c0_0000 if first == second => (64, None),
        0x4ac0_0000 if operand_register(first) => (32, Some(first)),
        0xcac0_0000 if operand_register(first) => (64, Some(first)),
        _ => return None,
    };
    if !operand_register(second)
        || !matches!(destination, 0 | 4..=8 | 11..=15 | 19..=28)
        || (xor_with.is_some() && destination == 0)
    {
        return None;
    }
    Some(Literal {
        width,
        amount: ((word >> 10) & 63) as u8,
        source: second,
        destination,
        xor_with,
    })
}

pub(crate) fn source_width(function: &Function) -> Option<u8> {
    let Ty::Unsigned(width @ (32 | 64)) = function.result else {
        return None;
    };
    let word = function.result;
    let amount = Ty::Unsigned(64);
    if function.parameters != 2
        || function.locals.get(..2) != Some(&[word, amount])
        || function.host_io
        || function.borrowed_result.is_some()
        || !function.reads.is_empty()
        || !function.proof.writes.is_empty()
        || !function.calls.is_empty()
        || !function.body.statements.is_empty()
    {
        return None;
    }
    let (right, left) = binary(function.body.tail.as_deref()?, Binary::BitOr, word)?;
    let (from_right, right_count) = binary(right, Binary::ShiftRight, word)?;
    let (from_left, left_count) = binary(left, Binary::ShiftLeft, word)?;
    let (extent, complement) = binary(left_count, Binary::Subtract, amount)?;
    (local(from_right, 0, word)
        && local(from_left, 0, word)
        && local(right_count, 1, amount)
        && local(complement, 1, amount)
        && extent.ty == amount
        && matches!(extent.kind, ExprKind::Number(n) if n == u64::from(width)))
    .then_some(width)
}

fn binary(expr: &Expr, op: Binary, ty: Ty) -> Option<(&Expr, &Expr)> {
    match &expr.kind {
        ExprKind::Binary {
            op: actual,
            left,
            right,
            ..
        } if *actual == op && expr.ty == ty => Some((left, right)),
        _ => None,
    }
}

fn local(expr: &Expr, slot: usize, ty: Ty) -> bool {
    expr.ty == ty && matches!(expr.kind, ExprKind::Local(actual) if actual == slot)
}
