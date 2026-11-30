// Copyright Bret Taylor

//! Check straight-line consumption and repacking of typed storage owners.

use std::collections::BTreeMap;

use truss::digest::{Digest, sha256};

use crate::{
    ir::{Element, Expr, ExprKind, Function, OwnedFields, Program, ScopeCheck, Stmt, Ty},
    proof::{Predicate, ProofStorage},
};

#[derive(Clone, Copy, Eq, PartialEq)]
struct Owner {
    local: usize,
    offset: usize,
    element: Element,
}

type Shape = Vec<(usize, Element)>;
type Live = BTreeMap<(usize, usize), Owner>;
type Returned = BTreeMap<usize, Owner>;

pub(crate) fn subject(
    definition: Digest,
    program: &Program,
    function: &Function,
) -> Option<[u8; 32]> {
    let proof = &function.proof;
    if !function.host_io
        || !proof.no_trap
        || proof.terminates
        || proof.stream_io
        || proof.deterministic_bytes
        || !proof.requires.is_empty()
        || !proof.writes.is_empty()
        || !function.reads.is_empty()
        || !function.calls.is_empty()
        || function.borrowed_result.is_some()
    {
        return None;
    }
    let mut live = Live::new();
    for (local, &ty) in function
        .locals
        .get(..function.parameters)?
        .iter()
        .enumerate()
    {
        for (offset, element) in shape(program, ty)? {
            live.insert(
                (local, offset),
                Owner {
                    local,
                    offset,
                    element,
                },
            );
        }
    }
    if live.is_empty() {
        return None;
    }
    let entry = live.clone();
    let mut released = false;
    let mut returning = None;
    for statement in &function.body.statements {
        match statement {
            Stmt::ScopeCheck(ScopeCheck::EndLoans) => {}
            Stmt::Eval(value) if returning.is_none() => {
                release(function, &mut live, value)?;
                released = true;
            }
            Stmt::Return(value) if returning.is_none() => returning = Some(value),
            _ => return None,
        }
    }
    let result = match (returning, function.body.tail.as_deref()) {
        (Some(value), None) | (None, Some(value))
            if matches!(value.kind, ExprKind::ReleaseStorage { .. }) =>
        {
            if function.result != Ty::Unit {
                return None;
            }
            release(function, &mut live, value)?;
            released = true;
            Returned::new()
        }
        (Some(value), None) | (None, Some(value)) => {
            return_value(program, function, &mut live, value)?
        }
        (None, None) if function.result == Ty::Unit => Returned::new(),
        _ => return None,
    };
    if !released || !live.is_empty() {
        return None;
    }
    if let Some((slot, ensures)) = &proof.ensures
        && !frame(ensures, *slot, &entry, &result, 64)
    {
        return None;
    }
    let mut seal = b"truss-package-storage-moves-v1\0".to_vec();
    seal.extend_from_slice(definition.as_bytes());
    seal.extend_from_slice(function.name.as_bytes());
    Some(*sha256(&seal).as_bytes())
}

fn shape(program: &Program, ty: Ty) -> Option<Shape> {
    match ty {
        Ty::Storage { element } if element.bytes().is_some() => Some(vec![(0, element)]),
        Ty::Aggregate { id, words } if !program.opaque_types.contains_key(&id) => {
            let aggregate = program.owned_aggregates.get(&id)?;
            let OwnedFields::Record(fields) = &aggregate.fields else {
                return None;
            };
            let mut ordered = fields.clone();
            ordered.sort_unstable_by_key(|&(offset, _)| offset);
            let mut end = 0;
            let mut result = Vec::new();
            for (offset, field) in ordered {
                let Ty::Storage { element } = field else {
                    return None;
                };
                if offset != end || element.bytes().is_none() {
                    return None;
                }
                end += field.words();
                result.push((offset, element));
            }
            (!result.is_empty() && end == usize::from(words) && words == aggregate.words)
                .then_some(result)
        }
        _ => None,
    }
}

fn release(function: &Function, live: &mut Live, expression: &Expr) -> Option<()> {
    let ExprKind::ReleaseStorage {
        owner,
        return_on_nonempty: false,
    } = &expression.kind
    else {
        return None;
    };
    if expression.ty != Ty::Unit {
        return None;
    }
    let owner = take_storage(function, live, owner)?;
    (!owner.element.owned()).then_some(())
}

fn take_storage(function: &Function, live: &mut Live, expression: &Expr) -> Option<Owner> {
    let key = match expression.kind {
        ExprKind::MoveLocal(local) if function.locals.get(local) == Some(&expression.ty) => {
            (local, 0)
        }
        ExprKind::MoveField { local, offset } => (local, offset),
        _ => return None,
    };
    let Ty::Storage { element } = expression.ty else {
        return None;
    };
    let owner = live.remove(&key)?;
    (owner.element == element).then_some(owner)
}

fn return_value(
    program: &Program,
    function: &Function,
    live: &mut Live,
    value: &Expr,
) -> Option<Returned> {
    if value.ty != function.result {
        return None;
    }
    let mut returned = Returned::new();
    match &value.kind {
        ExprKind::Unit if value.ty == Ty::Unit => {}
        ExprKind::MoveLocal(_) | ExprKind::MoveField { .. }
            if matches!(value.ty, Ty::Storage { .. }) =>
        {
            returned.insert(0, take_storage(function, live, value)?);
        }
        ExprKind::Pack { tag: None, fields } => {
            let wanted = shape(program, value.ty)?;
            if wanted.len() != fields.len() || !matches!(value.ty, Ty::Aggregate { .. }) {
                return None;
            }
            for &(offset, element) in &wanted {
                let field = fields.iter().find(|(at, _)| *at == offset)?;
                let owner = take_storage(function, live, &field.1)?;
                if owner.element != element {
                    return None;
                }
                returned.insert(offset, owner);
            }
        }
        _ => return None,
    }
    Some(returned)
}

fn frame(
    clause: &Predicate,
    slot: usize,
    entry: &Live,
    returned: &Returned,
    remaining: usize,
) -> bool {
    if remaining == 0 {
        return false;
    }
    match clause {
        Predicate::Truth(true) => true,
        Predicate::And(a, b) => {
            frame(a, slot, entry, returned, remaining - 1)
                && frame(b, slot, entry, returned, remaining - 1)
        }
        Predicate::SameElements {
            destination,
            source,
            element,
        }
        | Predicate::SameAllocation {
            destination,
            source,
            element,
        } => {
            let origin = |place: &ProofStorage| {
                if place.old {
                    entry.get(&(place.local, place.offset.unwrap_or(0)))
                } else if place.local == slot {
                    returned.get(&place.offset.unwrap_or(0))
                } else {
                    None
                }
            };
            origin(destination)
                .zip(origin(source))
                .is_some_and(|(a, b)| a == b && a.element == *element)
        }
        _ => false,
    }
}
