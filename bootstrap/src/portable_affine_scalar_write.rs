// Copyright Bret Taylor

//! Versioned mutable word observations for source-proved point updates.
use super::{
    Check, Conditions, Judgment, Key, LITERAL_ORIGIN, OUTSIDE, Path, Value, evaluate_term,
    record_goal, slot_value, windows,
};
use crate::{
    ir::{Element, Function, Ty},
    proof::{ProofStorage, Term},
};
use std::collections::BTreeMap;

// One argument-owned scalar frame is enough to qualify precise word
// snapshots. Calls and moving storage use their own checked frame modes.
pub(super) fn origin(function: &Function) -> Option<usize> {
    if function.host_io || !function.proof.exposes_indexed_reads || function.proof.writes.len() != 1
    {
        return None;
    }
    let slot = *function.proof.writes.first()?;
    if function.locals[..function.parameters]
        .iter()
        .enumerate()
        .any(|(at, &ty)| {
            at != slot
                && super::bounds(ty).is_none()
                && (super::slice_element(ty).is_none() || super::mutable_slice(ty))
        })
    {
        return None;
    }
    let ty = function.locals.get(slot)?;
    matches!(
        ty,
        Ty::Slice {
            mutable: true,
            element: Element::Unsigned(16 | 32 | 64)
        }
    )
    .then_some(slot)
}

// The host writer has its own checked claim. Its only memory argument is
// the exclusive word view, so the call can invalidate just that owner.
pub(super) fn scoped_host_origin(function: &Function, scope: Option<usize>) -> Option<usize> {
    let effects = crate::proof_budget::storage_effects(&function.body).ok()?;
    let &[slot] = function.proof.writes.as_slice() else {
        return None;
    };
    if !function.host_io
        || scope.is_none()
        || function.representation_scope != scope
        || effects.allocates
        || effects.releases
        || function.borrowed_result.is_some()
        || function.locals[..function.parameters]
            .iter()
            .enumerate()
            .any(|(at, &ty)| at != slot && super::bounds(ty).is_none())
    {
        return None;
    }
    matches!(
        function.locals.get(slot)?,
        Ty::Slice {
            mutable: true,
            element: Element::Unsigned(64)
        }
    )
    .then_some(slot)
}

pub(super) fn tracked(path: &Path, origin: usize, element: Ty) -> bool {
    path.word_frame == Some(origin)
        && origin < LITERAL_ORIGIN
        && matches!(element, Ty::Unsigned(16 | 32 | 64))
}

// A checked callee's word frame can borrow one live local allocation. The
// caller retains the owner and can observe the post-call generation.
pub(super) fn open_owned_loan(
    path: &mut Path,
    actuals: &[Value],
    slot: usize,
    ty: Ty,
    entry: bool,
) -> Check<()> {
    let Some(Value::Slice(view)) = actuals.get(slot) else {
        return Err(OUTSIDE.into());
    };
    let element = super::slice_element(ty).ok_or(OUTSIDE)?;
    let allocations = path.allocations.as_ref();
    if !view.mutable
        || view.element != element
        || view.offset != crate::linear::Linear::constant(0)
        || path.word_frame.is_some_and(|origin| origin != view.origin)
        || !path.values.iter().any(|place| {
            matches!(place, Some(Value::Storage(owner))
            if owner.origin == view.origin && owner.element == element
                && owner.length == view.length && allocations.map_or_else(
                    || path.owner_product && owner.origin == owner.allocation,
                    |allocations| if entry {
                        allocations.owns_unmoved(owner)
                    } else {
                        allocations.owns_fresh(owner)
                    },
                ))
        })
        || actuals.iter().enumerate().any(|(other_slot, actual)| {
            other_slot != slot
                && matches!(actual, Value::Slice(other) if other.origin == view.origin)
        })
    {
        return Err(OUTSIDE.into());
    }
    path.word_frame = Some(view.origin);
    Ok(())
}

// Checked constructor postconditions can observe the fresh result before a loan.
pub(super) fn observe_owned_result(path: &mut Path, result: &Value) {
    fn origin(value: &Value) -> Option<usize> {
        match value {
            Value::Storage(storage) if matches!(storage.element, Ty::Unsigned(16 | 32 | 64)) => {
                Some(storage.origin)
            }
            Value::OwnedStorage { fields, .. } => {
                fields.iter().find_map(|field| origin(&field.value))
            }
            _ => None,
        }
    }
    if let Some(origin) = origin(result) {
        path.word_frame = Some(origin);
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn range(
    mut path: Path,
    entry: &[Value],
    old: bool,
    places: (ProofStorage, ProofStorage),
    range: (&Term, &Term),
    element: Ty,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let (to, from) = places;
    if old || to.offset.is_some() || from.offset.is_some() || to.old == from.old {
        return Err(OUTSIDE.into());
    }
    let resolve = |place: ProofStorage| slot_value(place.local, &path, entry, place.old)?.slice();
    let destination = resolve(to)?;
    let source = resolve(from)?;
    if !tracked(&path, destination.origin, element)
        || destination.origin != source.origin
        || destination.element != element
        || source.element != element
        || !windows::direct_equality(&path, &destination.offset, &source.offset)?
    {
        return Err(OUTSIDE.into());
    }
    let start = evaluate_term(range.0, &mut path, entry, false, remaining, roots)?;
    let count = evaluate_term(range.1, &mut path, entry, false, remaining, roots)?;
    record_goal(roots, &path.facts, start.clone())?;
    record_goal(roots, &path.facts, count.clone())?;
    for length in [destination.length, source.length] {
        record_goal(
            roots,
            &path.facts,
            length.sub(start.clone())?.sub(count.clone())?,
        )?;
    }
    if windows::direct_equality(&path, &count, &crate::linear::Linear::constant(0))? {
        return Ok(vec![(path, true)]);
    }
    let start = destination.offset.add(start)?;
    if !path.source_frames {
        return windows::word_call_frame(path, destination.origin, start, count);
    }
    let valid = windows::word_frame_known(&path, destination.origin, &start, &count)?;
    Ok(vec![(path, valid)])
}
