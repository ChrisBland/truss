// Copyright Bret Taylor

//! Tail-call a checked allocation at the caller's original capacity.

use std::collections::BTreeSet;

use truss::digest::{Digest, sha256};

use crate::{
    ir::{Callee, ExprKind, Function, Program, ScopeCheck, Stmt, Ty},
    proof::{Comparison, Predicate, Term},
};

pub(crate) fn subject(
    definition: Digest,
    program: &Program,
    function: &Function,
    admitted: &BTreeSet<usize>,
) -> Option<[u8; 32]> {
    let mut statements = function
        .body
        .statements
        .iter()
        .filter(|statement| !matches!(statement, Stmt::ScopeCheck(ScopeCheck::EndLoans)));
    let call = match (
        statements.next(),
        statements.next(),
        function.body.tail.as_deref(),
    ) {
        (None, None, Some(call)) | (Some(Stmt::Return(call)), None, None) => call,
        _ => return None,
    };
    let ExprKind::Call {
        callee: Callee::Function(id),
        args,
    } = &call.kind
    else {
        return None;
    };
    let callee = program.functions.get(*id)?;
    if function.calls != [*id]
        || !admitted.contains(id)
        || callee.representation_scope.is_none()
        || callee.representation_scope == function.representation_scope
        || callee.provider_specialization.is_none()
        || !matches!(args.as_slice(), [argument]
            if argument.ty == Ty::Unsigned(64) && matches!(argument.kind, ExprKind::Local(0)))
        || call.ty != function.result
        || callee.result != function.result
        || allocation(function)? != allocation(callee)?
    {
        return None;
    }
    let mut seal = b"truss-package-storage-allocation-call-v1\0".to_vec();
    seal.extend_from_slice(definition.as_bytes());
    seal.extend_from_slice(function.name.as_bytes());
    Some(*sha256(&seal).as_bytes())
}

fn allocation(function: &Function) -> Option<(u64, u64)> {
    let proof = &function.proof;
    if function.parameters != 1
        || function.locals.first() != Some(&Ty::Unsigned(64))
        || function.borrowed_result.is_some()
        || !function.host_io
        || !function.reads.is_empty()
        || !proof.writes.is_empty()
        || !proof.no_trap
        || proof.stream_io
        || proof.terminates
        || proof.deterministic_bytes
        || !proof.requires.is_empty()
    {
        return None;
    }
    let (
        result,
        Predicate::ResultMatch {
            local,
            offset: 0,
            check_tag: false,
            arms,
        },
    ) = proof.ensures.as_ref()?
    else {
        return None;
    };
    if local != result || arms.len() != 2 {
        return None;
    }
    let mut success = None;
    let mut failure = None;
    for (tag, predicate) in arms {
        match predicate {
            Predicate::And(left, right) if fact(left, *result) | fact(right, *result) == 3 => {
                success = Some(*tag);
            }
            Predicate::AllocationRejected {
                local,
                offset: 1,
                bytes: None,
            } if local == result => failure = Some(*tag),
            _ => return None,
        }
    }
    Some((success?, failure?))
}

fn fact(predicate: &Predicate, result: usize) -> u8 {
    let Predicate::Compare(Comparison::Equal, left, right) = predicate else {
        return 0;
    };
    for (field, expected) in [(left, right), (right, left)] {
        match (field, expected) {
            (
                Term::Field {
                    local,
                    offset: 2,
                    ty: Ty::Unsigned(64),
                },
                Term::Constant(0),
            ) if *local == result => return 1,
            (
                Term::Field {
                    local,
                    offset: 3,
                    ty: Ty::Unsigned(64),
                },
                Term::Local(0),
            ) if *local == result => return 2,
            _ => {}
        }
    }
    0
}
