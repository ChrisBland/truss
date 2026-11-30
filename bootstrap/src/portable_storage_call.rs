// Copyright Bret Taylor

//! Apply a checked transfer claim to two concrete, moved storage owners.

use std::collections::BTreeMap;

use truss::digest::{Digest, sha256};

use crate::{
    ir::{Callee, Element, Expr, ExprKind, Function, ScopeCheck, Stmt, Ty},
    proof::{Comparison, Predicate, ProofStorage, Term},
    syntax,
};

pub(crate) fn subject(
    definition: Digest,
    function: &Function,
    implementation: &syntax::Function,
    transfers: &BTreeMap<usize, usize>,
) -> Option<[u8; 32]> {
    let Ty::Storage { element } = function.result else {
        return None;
    };
    let proof = &function.proof;
    if !function.host_io
        || !proof.no_trap
        || proof.terminates
        || proof.stream_io
        || proof.deterministic_bytes
        || !proof.writes.is_empty()
        || !function.reads.is_empty()
        || function.borrowed_result.is_some()
        || function.parameters != 2
        || function.locals.get(..2) != Some(&[function.result; 2])
    {
        return None;
    }
    let call = tail_call(function, implementation)?;
    let ExprKind::Call {
        callee: Callee::Function(id),
        args,
    } = &call.kind
    else {
        return None;
    };
    let [first, second] = args.as_slice() else {
        return None;
    };
    let (source, destination) = if *transfers.get(id)? == 0 {
        (second, first)
    } else {
        (first, second)
    };
    let ExprKind::MoveLocal(source_slot) = source.kind else {
        return None;
    };
    let ExprKind::MoveLocal(destination_slot) = destination.kind else {
        return None;
    };
    if function.calls != [*id]
        || call.ty != function.result
        || source.ty != call.ty
        || destination.ty != call.ty
        || source_slot == destination_slot
        || source_slot >= 2
        || destination_slot >= 2
    {
        return None;
    }
    let (result_slot, ensures) = proof.ensures.as_ref()?;
    let roles = Roles {
        source: source_slot,
        destination: destination_slot,
        result: *result_slot,
        element,
    };
    let premises = proof.requires.iter().try_fold(0, |seen, predicate| {
        add_mask(seen, conjunction(predicate, &|p| roles.premise(p), 3)?)
    })?;
    let guarantees = conjunction(ensures, &|predicate| roles.guarantee(predicate), 3)?;
    if premises != 3 || guarantees & 3 != 3 {
        return None;
    }
    let mut seal = b"truss-package-storage-transfer-call-v1\0".to_vec();
    seal.extend_from_slice(definition.as_bytes());
    seal.extend_from_slice(function.name.as_bytes());
    Some(*sha256(&seal).as_bytes())
}

fn tail_call<'a>(function: &'a Function, implementation: &syntax::Function) -> Option<&'a Expr> {
    let source = implementation.body.as_ref()?;
    let (([], Some(call)) | ([syntax::Statement::Return(call, _)], None)) =
        (source.statements.as_slice(), source.tail.as_deref())
    else {
        return None;
    };
    let syntax::Expr::Call {
        path,
        type_arguments,
        ..
    } = call
    else {
        return None;
    };
    if path.len() != 1
        || !matches!(
            type_arguments.as_slice(),
            [syntax::Type::UInt8
                | syntax::Type::UInt16
                | syntax::Type::UnsignedWord
                | syntax::Type::Named(_)]
        )
    {
        return None;
    }
    let mut statements = function
        .body
        .statements
        .iter()
        .filter(|stmt| !matches!(stmt, Stmt::ScopeCheck(ScopeCheck::EndLoans)));
    match (
        statements.next(),
        statements.next(),
        function.body.tail.as_deref(),
    ) {
        (None, None, Some(call)) | (Some(Stmt::Return(call)), None, None) => Some(call),
        _ => None,
    }
}

fn add_mask(first: u8, second: u8) -> Option<u8> {
    (first & second == 0).then_some(first | second)
}

fn conjunction(predicate: &Predicate, leaf: &impl Fn(&Predicate) -> u8, depth: u8) -> Option<u8> {
    if depth == 0 {
        return None;
    }
    if let Predicate::And(first, second) = predicate {
        add_mask(
            conjunction(first, leaf, depth - 1)?,
            conjunction(second, leaf, depth - 1)?,
        )
    } else {
        let mask = leaf(predicate);
        (mask != 0).then_some(mask)
    }
}

struct Roles {
    source: usize,
    destination: usize,
    result: usize,
    element: Element,
}

impl Roles {
    fn premise(&self, predicate: &Predicate) -> u8 {
        let Predicate::Compare(op, left, right) = predicate else {
            return 0;
        };
        let empty = |term: &Term| matches!(term, Term::Length(slot) if *slot == self.destination);
        let zero = |term: &Term| matches!(term, Term::Constant(0));
        if *op == Comparison::Equal && (empty(left) && zero(right) || zero(left) && empty(right)) {
            return 1;
        }
        let capacity =
            |term: &Term| matches!(term, Term::StorageCapacity(slot) if *slot == self.destination);
        let length = |term: &Term| matches!(term, Term::Length(slot) if *slot == self.source);
        if *op == Comparison::GreaterEqual && capacity(left) && length(right)
            || *op == Comparison::LessEqual && length(left) && capacity(right)
        {
            2
        } else {
            0
        }
    }

    fn guarantee(&self, predicate: &Predicate) -> u8 {
        let source = |place: &ProofStorage| {
            place.offset.is_none() && place.old && place.local == self.source
        };
        let result = |place: &ProofStorage| {
            place.offset.is_none() && !place.old && place.local == self.result
        };
        if let Predicate::SameElements {
            destination,
            source: prior,
            element,
        } = predicate
        {
            return if *element == self.element
                && (result(destination) && source(prior) || source(destination) && result(prior))
            {
                1
            } else {
                0
            };
        }
        let Predicate::Compare(Comparison::Equal, left, right) = predicate else {
            return 0;
        };
        for (live, old) in [(left, right), (right, left)] {
            let Term::Old(old) = old else { continue };
            if matches!(live, Term::StorageCapacity(slot) if *slot == self.result)
                && matches!(old.as_ref(), Term::StorageCapacity(slot) if *slot == self.destination)
            {
                return 2;
            }
            if matches!(live, Term::Length(slot) if *slot == self.result)
                && matches!(old.as_ref(), Term::Length(slot) if *slot == self.source)
            {
                return 4;
            }
        }
        0
    }
}
