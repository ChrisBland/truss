// Copyright Bret Taylor

//! Total typed operations on the provider's own inline resource records.
//! The ordinary ownership pass proves the availability of each owned value
//! and loan. This rule checks forward execution without a source trap,
//! contingent on approved scalar host adapters and checked callees returning.

use std::collections::BTreeSet;

use truss::digest::{Digest, sha256};

use crate::ir::{
    Binary, Block, Callee, Element, Expr, ExprKind, Function, Program, ScopeCheck, Stmt, Ty,
};

const OUTSIDE: &str = "operation is outside the portable resource control fragment";

pub(crate) fn subject(
    definition: Digest,
    program: &Program,
    function: &Function,
    implementation: &crate::syntax::Function,
    callees: &BTreeSet<usize>,
) -> Result<[u8; 32], String> {
    let scope = function.representation_scope.ok_or(OUTSIDE)?;
    let packed = function.locals[..function.parameters]
        .iter()
        .copied()
        .chain([function.result])
        .any(|ty| packed_resource(program, scope, ty));
    let rule = Rule {
        program,
        function,
        scope,
        callees,
        packed,
    };
    let proof = &function.proof;
    if !packed && (function.host_io || !function.calls.is_empty())
        || packed && proof.terminates
        || function.borrowed_result.is_some()
        || !proof.no_trap
        || proof.stream_io
        || proof.deterministic_bytes
        || !proof.requires.is_empty()
        || proof.ensures.is_some()
        || !proof.writes.is_empty()
        || !implementation.imports.is_empty()
        || !implementation.requires.is_empty()
        || implementation.ensures.is_some()
        || implementation.deterministic_bytes
        || !function.reads.iter().all(|&slot| {
            slot < function.parameters && rule.shared_resource(function.locals[slot]).is_some()
        })
        || !function
            .locals
            .iter()
            .copied()
            .all(|ty| rule.value(ty) || rule.shared_resource(ty).is_some())
        || !rule.value(function.result)
        || !function
            .locals
            .iter()
            .copied()
            .chain([function.result])
            .any(|ty| rule.resource(ty).is_some() || rule.shared_resource(ty).is_some())
    {
        return Err(OUTSIDE.into());
    }
    crate::proof_budget::function_depth(&function.body)?;
    if !rule.block(&function.body) {
        return Err(OUTSIDE.into());
    }
    let mut bytes = b"truss-package-resource-control-v1\0".to_vec();
    bytes.extend_from_slice(definition.as_bytes());
    bytes.extend_from_slice(function.name.as_bytes());
    Ok(*sha256(&bytes).as_bytes())
}

struct Rule<'a> {
    program: &'a Program,
    function: &'a Function,
    scope: usize,
    callees: &'a BTreeSet<usize>,
    packed: bool,
}

fn packed_array(ty: Ty) -> Option<Ty> {
    let Ty::Array {
        element: Element::Unsigned(bits @ (8 | 16 | 32 | 64)),
        len,
    } = ty
    else {
        return None;
    };
    (len != 0).then_some(Ty::Unsigned(bits))
}

fn packed_resource(program: &Program, scope: usize, ty: Ty) -> bool {
    let Ty::Aggregate { id, .. } = ty else {
        return false;
    };
    program.resource_types.contains(&id)
        && program.opaque_types.get(&id) == Some(&scope)
        && program.direct_record_fields.get(&id).is_some_and(|fields| {
            fields
                .iter()
                .filter(|&&(_, ty)| packed_array(ty).is_some())
                .count()
                == 1
                && fields
                    .iter()
                    .all(|&(_, ty)| packed_array(ty).is_some() || scalar(ty))
        })
}

fn scalar(ty: Ty) -> bool {
    matches!(ty, Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_))
}

impl Rule<'_> {
    fn resource(&self, ty: Ty) -> Option<&[(usize, Ty)]> {
        let Ty::Aggregate { id, .. } = ty else {
            return None;
        };
        (self.program.opaque_types.get(&id) == Some(&self.scope))
            .then(|| {
                self.program
                    .direct_record_fields
                    .get(&id)
                    .filter(|fields| {
                        fields
                            .iter()
                            .all(|&(_, ty)| !matches!(ty, Ty::Array { .. }))
                            || self.packed && packed_resource(self.program, self.scope, ty)
                    })
                    .map(Vec::as_slice)
            })
            .flatten()
    }

    fn shared_resource(&self, ty: Ty) -> Option<&[(usize, Ty)]> {
        if ty.borrow_mutability() != Some(false) {
            return None;
        }
        self.resource(ty.record_pointee()?)
    }

    fn value(&self, ty: Ty) -> bool {
        match ty {
            Ty::Unit | Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_) => true,
            Ty::Aggregate { id, .. } => {
                self.resource(ty).is_some()
                    || self.program.flat_scalar_variants.contains_key(&id)
                    || self.program.flat_scalar_records.contains_key(&id)
            }
            _ => false,
        }
    }

    fn block(&self, block: &Block) -> bool {
        block.statements.iter().all(|stmt| match stmt {
            Stmt::Set(_, item) | Stmt::Eval(item) | Stmt::Return(item) => self.expr(item),
            Stmt::ScopeCheck(ScopeCheck::EndLoans) => true,
            _ => false,
        }) && block.tail.as_deref().is_none_or(|tail| self.expr(tail))
    }

    fn exact_fields(&self, shape: &[(usize, Ty)], actual: &[(usize, Expr)]) -> bool {
        shape.len() == actual.len()
            && shape.iter().all(|&(offset, ty)| {
                actual.iter().filter(|(at, _)| *at == offset).count() == 1
                    && actual
                        .iter()
                        .any(|(at, item)| *at == offset && item.ty == ty && self.initializer(item))
            })
    }

    fn initializer(&self, item: &Expr) -> bool {
        if self.packed
            && let Some(element) = packed_array(item.ty)
        {
            let ExprKind::RepeatArray(value) = &item.kind else {
                return false;
            };
            return value.ty == element && self.expr(value);
        }
        self.expr(item)
    }

    fn argument(&self, item: &Expr) -> bool {
        if let ExprKind::BorrowRecord { local, offset: 0 } = item.kind
            && let Some(ty) = item.ty.record_pointee()
        {
            return packed_resource(self.program, self.scope, ty)
                && self.function.locals.get(local) == Some(&ty)
                && (item.ty.borrow_mutability() == Some(false)
                    || self.function.mutable_locals.contains(&local));
        }
        self.expr(item)
    }

    fn expr(&self, item: &Expr) -> bool {
        if !self.value(item.ty) {
            return false;
        }
        match &item.kind {
            ExprKind::Unit => true,
            ExprKind::Number(_) => matches!(item.ty, Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_)),
            ExprKind::Local(_) => self.resource(item.ty).is_none(),
            ExprKind::MoveLocal(local) => {
                self.resource(item.ty).is_some()
                    && self.function.locals.get(*local) == Some(&item.ty)
            }
            ExprKind::Consume(local) => self
                .function
                .locals
                .get(*local)
                .is_some_and(|&ty| self.resource(ty).is_some()),
            ExprKind::Pack { tag, fields } => {
                if let Some(shape) = self.resource(item.ty) {
                    return tag.is_none() && self.exact_fields(shape, fields);
                }
                let Ty::Aggregate { id, .. } = item.ty else {
                    return false;
                };
                let Some(tag) = tag.and_then(|tag| usize::try_from(tag).ok()) else {
                    return false;
                };
                self.program
                    .flat_scalar_variants
                    .get(&id)
                    .and_then(|shapes| shapes.get(tag))
                    .is_some_and(|shape| self.exact_fields(shape, fields))
            }
            ExprKind::Project { base, offset } => {
                let Ty::Aggregate { id, words } = base.ty else {
                    return false;
                };
                self.program
                    .flat_scalar_records
                    .get(&id)
                    .is_some_and(|fields| {
                        fields.len() == usize::from(words) && fields.get(*offset) == Some(&item.ty)
                    })
                    && self.expr(base)
            }
            ExprKind::ReadBorrowedField { local, offset } => {
                let ty = self.function.locals[*local];
                let shared = self.function.reads.contains(local)
                    && self
                        .shared_resource(ty)
                        .is_some_and(|shape| shape.contains(&(*offset, item.ty)));
                shared
                    || self
                        .resource(ty)
                        .is_some_and(|shape| shape.contains(&(*offset, item.ty)))
            }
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
            } => {
                self.expr(left)
                    && self.expr(right)
                    && left.ty == right.ty
                    && self.resource(left.ty).is_none()
            }
            ExprKind::Binary {
                op: Binary::And | Binary::Or,
                left,
                right,
                checked: false,
            } if self.packed => {
                left.ty == Ty::Bool && right.ty == Ty::Bool && self.expr(left) && self.expr(right)
            }
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } if self.packed => {
                let target = &self.program.functions[*id];
                self.callees.contains(id)
                    && target.representation_scope == Some(self.scope)
                    && target.proof.no_trap
                    && target.proof.requires.is_empty()
                    && (!target.host_io || self.function.host_io)
                    && args.iter().all(|argument| self.argument(argument))
            }
            ExprKind::Call {
                callee: Callee::External(import),
                args,
            } if self.packed => {
                self.function.host_io
                    && import.external_abi().is_some_and(|abi| {
                        abi.projections.is_empty()
                            && abi.reads.is_empty()
                            && abi.writes.is_empty()
                            && (abi.result == Ty::Unit || scalar(abi.result))
                            && abi.params.iter().all(|&ty| scalar(ty))
                            && abi.params.iter().copied().eq(args.iter().map(|arg| arg.ty))
                    })
                    && args.iter().all(|argument| self.expr(argument))
            }
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } => {
                self.expr(condition)
                    && self.block(then_body)
                    && else_body.as_ref().is_none_or(|other| self.block(other))
            }
            _ => false,
        }
    }
}
