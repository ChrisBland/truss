// Copyright Bret Taylor

//! Trap-free forwarding over a directly contained, package-bound resource.
//! Core validation supplies initialization, nominal field identity, ownership,
//! and effect checks. This rule supplies checked call and control-flow premises
//! without interpreting any private field of the imported provider.

use std::collections::BTreeSet;

use truss::digest::{Digest, sha256};

use crate::{
    ir::{Block, Callee, Expr, ExprKind, Function, OwnedFields, Program, ScopeCheck, Stmt, Ty},
    proof_budget, syntax,
};

pub(super) fn subject(
    definition: Digest,
    program: &Program,
    function: &Function,
    implementation: &syntax::Function,
    callees: &BTreeSet<usize>,
) -> Option<[u8; 32]> {
    let scope = function.representation_scope?;
    let proof = &function.proof;
    if implementation.imports.is_empty()
        || !implementation.requires.is_empty()
        || implementation.ensures.is_some()
        || implementation.deterministic_bytes
        || !proof.no_trap
        || !proof.requires.is_empty()
        || proof.ensures.is_some()
        || proof.deterministic_bytes
        || proof.stream_io
        || function.borrowed_result.is_some()
        || function.calls.is_empty()
        || !function
            .locals
            .iter()
            .copied()
            .chain([function.result])
            .map(|ty| ty.record_pointee().unwrap_or(ty))
            .any(|ty| contains_imported_resource(program, scope, ty))
    {
        return None;
    }

    proof_budget::function_depth(&function.body).ok()?;
    let check = Check {
        program,
        function,
        callees,
        scope,
    };
    if !check.block(&function.body) {
        return None;
    }
    let mut bytes = b"truss-package-imported-owner-control-v1\0".to_vec();
    bytes.extend_from_slice(definition.as_bytes());
    bytes.extend_from_slice(function.name.as_bytes());
    Some(*sha256(&bytes).as_bytes())
}

fn imported_resource(program: &Program, scope: usize, ty: Ty) -> bool {
    matches!(ty, Ty::Aggregate { id, .. }
        if program.opaque_types.get(&id).is_some_and(|&owner| owner != scope)
            && program.resource_types.contains(&id))
}

fn contains_imported_resource(program: &Program, scope: usize, ty: Ty) -> bool {
    let Ty::Aggregate { id, .. } = ty else {
        return false;
    };
    program.opaque_types.get(&id) == Some(&scope)
        && program.owned_aggregates.get(&id).is_some_and(|layout| {
            matches!(&layout.fields, OwnedFields::Record(fields)
                if fields.iter().any(|&(_, ty)| imported_resource(program, scope, ty)))
        })
}

fn encloses_storage(program: &Program, ty: Ty, depth: usize) -> bool {
    match ty {
        Ty::Storage { .. } => true,
        Ty::Aggregate { id, .. } if depth < 16 => {
            program
                .owned_aggregates
                .get(&id)
                .is_some_and(|layout| match &layout.fields {
                    OwnedFields::Record(fields) => fields
                        .iter()
                        .any(|&(_, field)| encloses_storage(program, field, depth + 1)),
                    OwnedFields::Tagged(variants) => variants
                        .iter()
                        .flatten()
                        .any(|&(_, field)| encloses_storage(program, field, depth + 1)),
                })
        }
        Ty::Aggregate { .. } => true,
        _ => false,
    }
}

struct Check<'a> {
    program: &'a Program,
    function: &'a Function,
    callees: &'a BTreeSet<usize>,
    scope: usize,
}

impl Check<'_> {
    fn block(&self, block: &Block) -> bool {
        block.statements.iter().all(|statement| match statement {
            Stmt::Set(_, value) | Stmt::Eval(value) | Stmt::Return(value) => self.expr(value),
            Stmt::ScopeCheck(ScopeCheck::EndLoans) => true,
            _ => false,
        }) && block.tail.as_deref().is_none_or(|tail| self.expr(tail))
    }

    fn expr(&self, value: &Expr) -> bool {
        match &value.kind {
            ExprKind::Unit
            | ExprKind::Number(_)
            | ExprKind::Local(_)
            | ExprKind::MoveLocal(_)
            | ExprKind::BorrowRecord { .. }
            | ExprKind::ReadBorrowedField { .. } => true,
            ExprKind::MoveField { .. } => {
                // Checked affine replay tracks the metadata on this move.
                !imported_resource(self.program, self.scope, value.ty)
                    || !encloses_storage(self.program, value.ty, 0)
            }
            ExprKind::Pack { tag: None, fields } => {
                contains_imported_resource(self.program, self.scope, value.ty)
                    && fields.iter().all(|(_, field)| self.expr(field))
            }
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } => {
                if !self.callees.contains(id) {
                    return false;
                }
                let target = &self.program.functions[*id];
                target
                    .representation_scope
                    .is_some_and(|scope| scope != self.scope)
                    && target.proof.no_trap
                    && target.proof.requires.is_empty()
                    && (!self.function.proof.terminates || target.proof.terminates)
                    && args.iter().all(|arg| self.expr(arg))
            }
            _ => false,
        }
    }
}
