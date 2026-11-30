// Copyright Bret Taylor

//! Check trap-free typed control flow with a finite source-level traversal.
//!
//! The typed core has already checked initialization, ownership, and effects.
//! Scalar host calls require their declared returning ABI. This rule assumes
//! no host progress and establishes no equation about returned host values.

use std::collections::{BTreeMap, BTreeSet};

use truss::digest::{Digest, sha256};

use crate::{
    host::Import,
    ir::{Binary, Block, Callee, Expr, ExprKind, Function, Program, ScopeCheck, Stmt, Ty},
    proof_budget, syntax,
};

const OUTSIDE: &str = "operation is outside the portable trap-free control-flow fragment";

pub(crate) fn subject(
    definition: Digest,
    program: &Program,
    function: &Function,
    implementation: &syntax::Function,
    helpers: &BTreeSet<usize>,
) -> Result<[u8; 32], String> {
    let proof = &function.proof;
    if !proof.no_trap
        || !proof.requires.is_empty()
        || proof.ensures.is_some()
        || proof.terminates
        || proof.deterministic_bytes
        || proof.stream_io
        || function
            .calls
            .iter()
            .any(|id| !helpers.contains(id) || !program.functions[*id].proof.requires.is_empty())
        || !function.reads.is_empty()
        || !proof.writes.is_empty()
        || function.borrowed_result.is_some()
        || !implementation.requires.is_empty()
        || implementation.ensures.is_some()
        || implementation.terminates
        || implementation.deterministic_bytes
        || !implementation.imports.is_empty()
        || !function.locals.iter().all(|ty| admits_type(program, *ty))
        || !admits_type(program, function.result)
    {
        return Err(OUTSIDE.into());
    }
    proof_budget::function_depth(&function.body)?;
    if !admits_block(&function.body, helpers) {
        return Err(OUTSIDE.into());
    }

    let mut bytes = b"truss-package-checked-provider-v1\0".to_vec();
    bytes.extend_from_slice(definition.as_bytes());
    bytes.extend_from_slice(function.name.as_bytes());
    Ok(*sha256(&bytes).as_bytes())
}

/// Traverse local monomorphic calls. Imported routines have separate proofs;
/// typed transfer instances use their separately checked private template.
pub(crate) fn check_calls(
    program: &Program,
    local: &BTreeSet<usize>,
    imported: &BTreeSet<usize>,
    transfer_instances: &BTreeMap<usize, usize>,
) -> Result<(), String> {
    let mut incoming: BTreeMap<_, usize> = local.iter().map(|&id| (id, 0)).collect();
    for &id in local {
        for callee in &program.functions[id].calls {
            if let Some(count) = incoming.get_mut(callee) {
                *count += 1;
            } else if !imported.contains(callee) && !transfer_instances.contains_key(callee) {
                return Err(format!(
                    "{}: call to {} has no portable proof",
                    program.functions[id].name, program.functions[*callee].name,
                ));
            }
        }
    }
    let mut ready: Vec<_> = incoming
        .iter()
        .filter_map(|(&id, &count)| (count == 0).then_some(id))
        .collect();
    let mut remaining = local.len();
    while let Some(id) = ready.pop() {
        remaining -= 1;
        for callee in &program.functions[id].calls {
            if let Some(count) = incoming.get_mut(callee) {
                *count -= 1;
                if *count == 0 {
                    ready.push(*callee);
                }
            }
        }
    }
    if remaining != 0 {
        return Err("portable control-flow calls cannot form a recursive cycle".into());
    }
    Ok(())
}

fn admits_type(program: &Program, ty: Ty) -> bool {
    match ty {
        Ty::Unit | Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_) => true,
        Ty::Aggregate { id, .. } => {
            !program.opaque_types.contains_key(&id) && !program.owned_aggregates.contains_key(&id)
        }
        _ => false,
    }
}

fn admits_block(block: &Block, helpers: &BTreeSet<usize>) -> bool {
    block.statements.iter().all(|statement| match statement {
        Stmt::Set(_, expression) | Stmt::Eval(expression) | Stmt::Return(expression) => {
            admits_expression(expression, helpers)
        }
        Stmt::ScopeCheck(ScopeCheck::EndLoans) => true,
        _ => false,
    }) && block
        .tail
        .as_deref()
        .is_none_or(|expression| admits_expression(expression, helpers))
}

fn admits_expression(expression: &Expr, helpers: &BTreeSet<usize>) -> bool {
    match &expression.kind {
        ExprKind::Unit | ExprKind::Number(_) | ExprKind::Local(_) => true,
        ExprKind::Pack { fields, .. } => fields
            .iter()
            .all(|(_, value)| admits_expression(value, helpers)),
        ExprKind::Binary {
            op:
                Binary::Equal
                | Binary::NotEqual
                | Binary::Less
                | Binary::LessEqual
                | Binary::Greater
                | Binary::GreaterEqual,
            left,
            right,
            checked: false,
        } => admits_expression(left, helpers) && admits_expression(right, helpers),
        ExprKind::If {
            condition,
            then_body,
            else_body,
        } => {
            admits_expression(condition, helpers)
                && admits_block(then_body, helpers)
                && else_body
                    .as_ref()
                    .is_none_or(|block| admits_block(block, helpers))
        }
        ExprKind::Call {
            callee:
                Callee::External(
                    Import::ClockMonotonic
                    | Import::WallClockSeconds
                    | Import::ProcessArgc
                    | Import::ProcessIdentity
                    | Import::ProcessParent,
                ),
            args,
        } => args
            .iter()
            .all(|argument| admits_expression(argument, helpers)),
        ExprKind::Call {
            callee: Callee::Function(id),
            args,
        } => {
            helpers.contains(id)
                && args
                    .iter()
                    .all(|argument| admits_expression(argument, helpers))
        }
        _ => false,
    }
}
