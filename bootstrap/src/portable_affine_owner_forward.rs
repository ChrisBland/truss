// Copyright Bret Taylor

//! Pure movement of the typed result of an independently checked call.

use super::{Check, OUTSIDE, Path, Value, Values, cell_bounds, owner_product, storage};
use crate::ir::{Expr, ExprKind, Function, OwnedFields, Program, Ty};

fn parameters(program: &Program, callee: &Function) -> Option<Vec<(usize, Ty)>> {
    let mut owners = Vec::new();
    if !callee.proof.requires.is_empty() || !callee.proof.writes.is_empty() {
        return None;
    }
    for (slot, &ty) in callee.locals[..callee.parameters].iter().enumerate() {
        if owner_product::element(program, ty).is_some() {
            if owners.iter().any(|&(_, prior)| prior == ty) {
                return None;
            }
            owners.push((slot, ty));
        } else if cell_bounds(program, ty).is_none() && ty.borrow_mutability() != Some(false) {
            return None;
        }
    }
    (owners.len() >= 2).then_some(owners)
}

fn check_fields(program: &Program, fields: &[(usize, Ty)], seen: &mut Vec<Ty>) -> bool {
    fields.iter().all(|&(_, ty)| {
        if owner_product::element(program, ty).is_some() {
            if seen.contains(&ty) {
                return false;
            }
            seen.push(ty);
            true
        } else if let Some(OwnedFields::Record(fields)) = owner_product::layout(program, ty) {
            check_fields(program, fields, seen)
        } else {
            cell_bounds(program, ty).is_some()
        }
    })
}

fn shape<'a>(
    program: &'a Program,
    callee: &Function,
) -> Option<(&'a OwnedFields, Vec<(usize, Ty)>)> {
    let parameters = parameters(program, callee)?;
    let layout = owner_product::layout(program, callee.result)?;
    let conserves = |fields: &[(usize, Ty)]| {
        let mut preserved = Vec::new();
        check_fields(program, fields, &mut preserved)
            && preserved.len() == parameters.len()
            && parameters.iter().all(|&(_, ty)| preserved.contains(&ty))
    };
    if match layout {
        OwnedFields::Record(fields) => conserves(fields),
        OwnedFields::Tagged(variants) => variants.iter().all(|fields| conserves(fields)),
    } {
        Some((layout, parameters))
    } else {
        None
    }
}

pub(super) fn admitted(program: &Program, callee: &Function) -> bool {
    shape(program, callee).is_some()
}

pub(super) fn token(value: &Value) -> Option<(usize, Ty)> {
    match value {
        Value::Storage(owner) => Some((owner.origin, owner.element)),
        Value::OpaqueStorage { origin, element } => Some((*origin, *element)),
        _ => None,
    }
}

fn result_value(
    program: &Program,
    path: &mut Path,
    ty: Ty,
    tag: Option<u64>,
    fields: &[(usize, Ty)],
    available: &[(Ty, usize)],
) -> Check<Value> {
    let fields = fields
        .iter()
        .map(|&(offset, ty)| {
            let value = if let Some(element) = owner_product::element(program, ty) {
                let &(_, origin) = available
                    .iter()
                    .find(|(expected, _)| *expected == ty)
                    .ok_or(OUTSIDE)?;
                Value::OpaqueStorage { origin, element }
            } else if let Some(OwnedFields::Record(children)) = owner_product::layout(program, ty) {
                result_value(program, path, ty, None, children, available)?
            } else {
                Value::from_cell(program, ty, path.fresh_cell(program, ty)?)
            };
            Ok(storage::Field { offset, ty, value })
        })
        .collect::<Check<Vec<_>>>()?;
    Ok(Value::OwnedStorage { ty, tag, fields })
}

pub(super) fn apply(
    program: &Program,
    callee: &Function,
    path: Path,
    actuals: &[Value],
) -> Check<Values> {
    let (layout, parameters) = shape(program, callee).ok_or(OUTSIDE)?;
    let mut available = Vec::with_capacity(parameters.len());
    for (slot, ty) in parameters {
        let (origin, element) = token(actuals.get(slot).ok_or(OUTSIDE)?).ok_or(OUTSIDE)?;
        if Some(element) != owner_product::element(program, ty)
            || available.iter().any(|&(_, prior)| prior == origin)
        {
            return Err(OUTSIDE.into());
        }
        available.push((ty, origin));
    }
    // The typed move owns each slot. Logical tokens track only conservation
    // here. Their old pointers and contents are deliberately unavailable.
    let cases: Vec<_> = match layout {
        OwnedFields::Record(fields) => vec![(None, fields)],
        OwnedFields::Tagged(variants) => variants
            .iter()
            .enumerate()
            .map(|(tag, fields)| (Some(tag as u64), fields))
            .collect(),
    };
    cases
        .into_iter()
        .map(|(tag, fields)| {
            let mut path = path.clone();
            let result = result_value(program, &mut path, callee.result, tag, fields, &available)?;
            Ok((path, result))
        })
        .collect()
}

// A direct typed product construction has no intervening writes or
// resource transitions. Replay preserves the exact argument descriptors.
pub(super) fn pack_shape<'a>(program: &Program, callee: &'a Function) -> Option<&'a Expr> {
    if callee.host_io
        || !callee.proof.writes.is_empty()
        || callee.borrowed_result.is_some()
        || !callee.body.statements.is_empty()
        || owner_product::layout(program, callee.result).is_none()
        || !callee.locals[..callee.parameters].iter().any(|&ty| {
            matches!(
                owner_product::layout(program, ty),
                Some(OwnedFields::Record(_))
            )
        })
    {
        return None;
    }
    let body = callee.body.tail.as_deref()?;
    exact_pack(program, callee, body).then_some(body)
}

fn exact_pack(program: &Program, callee: &Function, expression: &Expr) -> bool {
    match &expression.kind {
        ExprKind::Local(slot) if cell_bounds(program, expression.ty).is_some() => {
            callee.locals[..callee.parameters].get(*slot) == Some(&expression.ty)
        }
        ExprKind::MoveLocal(slot) => {
            callee.locals[..callee.parameters].get(*slot) == Some(&expression.ty)
        }
        ExprKind::Pack { fields, .. } => {
            owner_product::layout(program, expression.ty).is_some()
                && fields
                    .iter()
                    .all(|(_, value)| exact_pack(program, callee, value))
        }
        _ => false,
    }
}

pub(super) fn pack_value(expression: &Expr, actuals: &[Value]) -> Check<Value> {
    match &expression.kind {
        ExprKind::Local(slot) | ExprKind::MoveLocal(slot) => {
            actuals.get(*slot).cloned().ok_or_else(|| OUTSIDE.into())
        }
        ExprKind::Pack { tag, fields } => {
            let fields = fields
                .iter()
                .map(|(offset, value)| {
                    Ok(storage::Field {
                        offset: *offset,
                        ty: value.ty,
                        value: pack_value(value, actuals)?,
                    })
                })
                .collect::<Check<Vec<_>>>()?;
            Ok(Value::OwnedStorage {
                ty: expression.ty,
                tag: *tag,
                fields,
            })
        }
        _ => Err(OUTSIDE.into()),
    }
}
