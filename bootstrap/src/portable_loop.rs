// Copyright Bret Taylor

//! Reconstruct the entry and access bounds of a ranked prefix update.

use super::{Check, NodeTag, ParameterSort, SubjectBuilder, bundle, sha256};
use crate::{
    ir::{Binary, Block, Element, Expr, ExprKind, Function, ScopeCheck, Stmt, Ty},
    package::Loaded,
    proof::{Comparison, Predicate, PrefixProjection, PrefixRhs, ProofStorage, Term},
};

const OUTSIDE: &str = "function is outside the portable ranked prefix loop fragment";
const WORD: Ty = Ty::Unsigned(64);

pub(super) fn contains_loop(function: &Function) -> bool {
    function
        .body
        .statements
        .iter()
        .any(|statement| matches!(statement, Stmt::While { .. }))
}

pub(super) fn project(function: &Function, loaded: &Loaded) -> Check<Vec<u8>> {
    let Some(Ty::Slice {
        element: element @ Element::Unsigned(8 | 64),
        mutable: true,
    }) = function.locals.first().copied()
    else {
        return Err(OUTSIDE.into());
    };
    if function.parameters < 2
        || function.host_io
        || function.borrowed_result.is_some()
        || !function.calls.is_empty()
        || function.proof.writes != [0]
        || function.reads.iter().any(|&slot| slot != 0)
        || function.result != WORD
        || !function.proof.terminates
        || !function.proof.no_trap
    {
        return Err(OUTSIDE.into());
    }
    let mut statements = operations(&function.body);
    let result = match &function.body.tail {
        Some(tail) => tail.as_ref(),
        None => match statements.pop() {
            Some(Stmt::Return(value)) => value,
            _ => return Err(OUTSIDE.into()),
        },
    };
    let [
        Stmt::Set(counter, zero),
        Stmt::While {
            condition,
            body,
            proof,
        },
    ] = statements.as_slice()
    else {
        return Err(OUTSIDE.into());
    };
    let (before, stop) = components(condition, Binary::Less).ok_or(OUTSIDE)?;
    let ExprKind::Local(end) = stop.kind else {
        return Err(OUTSIDE.into());
    };
    if *counter < function.parameters
        || zero.ty != WORD
        || !literal(zero, 0)
        || before.ty != WORD
        || !local(before, *counter)
        || stop.ty != WORD
        || end == 0
        || end >= function.parameters
        || !local(result, end)
        || !proof
            .decreases
            .as_ref()
            .is_some_and(|rank| difference(rank, &Term::Local(end), &Term::Local(*counter)))
    {
        return Err(OUTSIDE.into());
    }
    let operations = operations(body);
    let [
        Stmt::Store { base, index, value },
        Stmt::Set(next, increment),
    ] = operations.as_slice()
    else {
        return Err(OUTSIDE.into());
    };
    let (previous, one) = components(increment, Binary::Add).ok_or(OUTSIDE)?;
    if *next != *counter
        || increment.ty != WORD
        || !local(previous, *counter)
        || !literal(one, 1)
        || !local(base, 0)
        || index.ty != WORD
        || !local(index, *counter)
        || value.ty != element.ty()
        || body
            .tail
            .as_ref()
            .is_some_and(|tail| !matches!(tail.kind, ExprKind::Unit))
    {
        return Err(OUTSIDE.into());
    }
    let value = match value.kind {
        ExprKind::Local(slot) if slot > 0 && slot < function.parameters => Term::Local(slot),
        ExprKind::Number(value) => Term::Constant(i128::from(value)),
        _ => return Err(OUTSIDE.into()),
    };
    let (result, ensures) = function.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    if contract_fields(ensures, *result, end, element, &value) != 7 {
        return Err("portable ranked loop result or write frame differs from its contract".into());
    }

    let parameters = function.locals[1..function.parameters]
        .iter()
        .map(|ty| match ty {
            Ty::Unsigned(8) => Ok(ParameterSort::UInt8),
            Ty::Unsigned(16) => Ok(ParameterSort::UInt16),
            Ty::Unsigned(32) => Ok(ParameterSort::UInt32),
            Ty::Unsigned(64) => Ok(ParameterSort::UInt64),
            _ => Err(OUTSIDE),
        });
    let mut sorts = vec![if element == Element::Unsigned(8) {
        ParameterSort::Bytes
    } else {
        ParameterSort::Words
    }];
    sorts.extend(parameters.collect::<Result<Vec<_>, _>>()?);
    let root = |sorts: &[ParameterSort], current: Option<usize>| -> Check<Vec<u8>> {
        let mut builder = SubjectBuilder::new(sorts)?;
        let mut premises = function
            .proof
            .requires
            .iter()
            .map(|rule| predicate(&mut builder, rule))
            .collect::<Check<Vec<_>>>()?;
        let end = builder.node(NodeTag::Parameter, end, 0)?;
        let length = builder.node(NodeTag::Length, 0, 0)?;
        let goal = if let Some(slot) = current {
            let position = builder.node(NodeTag::Parameter, slot, 0)?;
            premises.push(builder.node(NodeTag::Less, position, end)?);
            builder.node(NodeTag::Less, position, length)?
        } else {
            builder.node(NodeTag::LessEqual, end, length)?
        };
        builder.finish(&premises, goal)
    };
    let entry = root(&sorts, None)?;
    sorts.push(ParameterSort::UInt64);
    let iteration = root(&sorts, Some(function.parameters))?;
    let mut seal = b"truss-portable-prefix-loop-v1\0".to_vec();
    seal.extend_from_slice(loaded.source_id.as_bytes());
    seal.extend_from_slice(loaded.lock_id.as_bytes());
    seal.extend_from_slice(function.name.as_bytes());
    bundle::encode(sha256(&seal).as_bytes(), &[entry, iteration])
}

fn operations(block: &Block) -> Vec<&Stmt> {
    block
        .statements
        .iter()
        .filter(|stmt| !matches!(stmt, Stmt::ScopeCheck(ScopeCheck::EndLoans)))
        .collect()
}

fn local(expr: &Expr, slot: usize) -> bool {
    matches!(expr.kind, ExprKind::Local(at) if at == slot)
}

fn literal(expr: &Expr, number: u64) -> bool {
    matches!(expr.kind, ExprKind::Number(value) if value == number)
}

fn components(expr: &Expr, operator: Binary) -> Option<(&Expr, &Expr)> {
    match &expr.kind {
        ExprKind::Binary {
            op, left, right, ..
        } if *op == operator => Some((left, right)),
        _ => None,
    }
}

fn difference(term: &Term, left: &Term, right: &Term) -> bool {
    matches!(term, Term::Subtract(a, b) if same_operand(a, left) && same_operand(b, right))
}

fn same_operand(left: &Term, right: &Term) -> bool {
    match (left, right) {
        (Term::Local(a), Term::Local(b)) | (Term::Length(a), Term::Length(b)) => a == b,
        (Term::Constant(a), Term::Constant(b)) => a == b,
        _ => false,
    }
}

fn view(storage: &ProofStorage, old: bool) -> bool {
    storage.local == 0 && storage.offset.is_none() && storage.old == old
}

fn contract_fields(
    predicate: &Predicate,
    result: usize,
    end: usize,
    element: Element,
    value: &Term,
) -> u8 {
    match predicate {
        Predicate::And(a, b) => {
            let a = contract_fields(a, result, end, element, value);
            let b = contract_fields(b, result, end, element, value);
            if a == 0 || b == 0 || a & b != 0 {
                0
            } else {
                a | b
            }
        }
        Predicate::Compare(Comparison::Equal, Term::Local(slot), Term::Local(stop))
            if *slot == result && *stop == end =>
        {
            1
        }
        Predicate::SequencePrefix(prefix)
            if prefix.local == 0
                && prefix.storage_offset.is_none()
                && !prefix.entry
                && prefix.shift.is_none()
                && prefix.projection == PrefixProjection::Integer(element.ty())
                && prefix.comparison == Comparison::Equal
                && matches!(prefix.bound, Term::Local(slot) if slot == end)
                && matches!(&prefix.rhs, PrefixRhs::Fixed(expected) if same_operand(expected, value))
                && prefix.lower.is_none()
                && prefix.excluded.is_none()
                && prefix.mask.is_none()
                && prefix.witness.is_none() =>
        {
            2
        }
        Predicate::SameElementsRange {
            destination,
            source,
            start,
            count,
            element: actual,
        } if view(destination, false)
            && view(source, true)
            && *actual == element
            && matches!(start, Term::Local(slot) if *slot == end)
            && difference(count, &Term::Length(0), &Term::Local(end)) =>
        {
            4
        }
        _ => 0,
    }
}

fn operand(builder: &mut SubjectBuilder, term: &Term) -> Check<usize> {
    match term {
        Term::Local(slot) if *slot != 0 => builder.node(NodeTag::Parameter, *slot, 0),
        Term::Length(0) => builder.node(NodeTag::Length, 0, 0),
        Term::Constant(value) => builder.node(
            NodeTag::Literal,
            usize::from(u16::try_from(*value).map_err(|_| OUTSIDE)?),
            0,
        ),
        _ => Err(OUTSIDE.into()),
    }
}

fn predicate(builder: &mut SubjectBuilder, rule: &Predicate) -> Check<usize> {
    let (tag, left, right) = match rule {
        Predicate::And(a, b) => {
            return {
                let a = predicate(builder, a)?;
                let b = predicate(builder, b)?;
                builder.node(NodeTag::And, a, b)
            };
        }
        Predicate::Compare(op, a, b) => match op {
            Comparison::Equal => (NodeTag::Equal, a, b),
            Comparison::NotEqual => (NodeTag::NotEqual, a, b),
            Comparison::Less => (NodeTag::Less, a, b),
            Comparison::LessEqual => (NodeTag::LessEqual, a, b),
            Comparison::Greater => (NodeTag::Less, b, a),
            Comparison::GreaterEqual => (NodeTag::LessEqual, b, a),
        },
        _ => return Err(OUTSIDE.into()),
    };
    let left = operand(builder, left)?;
    let right = operand(builder, right)?;
    builder.node(tag, left, right)
}
