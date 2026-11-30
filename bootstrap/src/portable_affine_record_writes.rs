// Copyright Bret Taylor

//! Exact indexed writes to a typed nominal record view.

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, RecordField, RecordFields, Slice, Value,
    bounds, compare, evaluate_term, known_inequality, record_fields, record_goal, slot_value,
    windows,
};
use crate::{
    ir::{Element, Program, Ty},
    linear::Linear,
    proof::{Comparison, PairSpec, ProofStorage, Term},
};
use std::collections::BTreeMap;

#[derive(Clone)]
pub(super) struct Store {
    origin: usize,
    index: Linear,
    fields: Vec<Linear>,
    native: bool,
    generation: u32,
}

pub(super) fn native_view(slice: &Slice) -> bool {
    slice
        .record_fields
        .as_ref()
        .is_some_and(|fields| fields.native_mutable)
}

pub(super) fn projected_view(slice: &Slice) -> bool {
    slice.mutable
        && slice
            .record_fields
            .as_ref()
            .is_some_and(|fields| !fields.whole && !fields.native_mutable)
}

pub(super) fn invalidate_projected(path: &mut Path, slice: &Slice) {
    windows::forget(path, slice.origin);
    super::lex::forget_bounds(path, slice.origin);
    super::prefixes::forget_origin(path, slice.origin);
    path.projected_record_havoc.insert(slice.origin);
    path.record_reads
        .retain(|&(origin, _, _), _| origin != slice.origin);
    path.record_writes
        .retain(|write| write.origin != slice.origin);
}

pub(super) fn invalidate_owner_view(path: &mut Path, slice: &Slice) -> Check<()> {
    windows::forget_view(path, slice.clone())?;
    let epoch = path.record_owner_epochs.entry(slice.origin).or_default();
    *epoch = epoch.checked_add(1).ok_or(OUTSIDE)?;
    Ok(())
}

#[derive(Clone)]
pub(super) struct PrefixEpoch {
    origin: usize,
    epoch: u32,
    extent: Linear,
}

pub(super) fn observation_epoch(
    path: &Path,
    origin: usize,
    index: &Linear,
    mut epoch: u32,
) -> Check<u32> {
    for frame in path.record_prefix_epochs.iter().rev() {
        if frame.epoch == epoch
            && frame.origin == origin
            && known_inequality(&path.facts, &index.clone().sub(frame.extent.clone())?)
        {
            epoch -= 1;
        }
    }
    Ok(epoch)
}

pub(super) fn invalidate(path: &mut Path, slice: &Slice, prefix: Option<&Linear>) -> Check<()> {
    if !native_view(slice) || !slice.mutable {
        return Err(OUTSIDE.into());
    }
    windows::forget(path, slice.origin);
    super::lex::forget_bounds(path, slice.origin);
    super::adjacent::forget_writes(path, slice.origin, prefix);
    path.heap_edges.retain(|prior| prior.origin != slice.origin);
    if path.record_transposition == Some(slice.origin) {
        path.record_transposition = None;
    }
    let previous = path.record_generation;
    let epoch = previous.checked_add(1).ok_or(OUTSIDE)?;
    // Point writes have separate historical overlays. Retain this edge only
    // when the earlier observation table described the entire prior view.
    if let Some(extent) = prefix
        && path.record_prefix_epochs.len() < super::VIEW_LIMIT
        && written_points_at(path, slice.origin, previous)
            .next()
            .is_none()
    {
        path.record_prefix_epochs.push(PrefixEpoch {
            origin: slice.origin,
            epoch,
            extent: extent.clone(),
        });
    }
    path.record_generation = epoch;
    Ok(())
}

pub(super) fn owner_element(program: &Program, ty: Ty) -> Option<Ty> {
    let Ty::Storage {
        element: element @ Element::Record { words: 1..=8, .. },
    } = ty
    else {
        return None;
    };
    let ty = element.ty();
    let fields = record_fields(program, ty)?;
    fields
        .iter()
        .all(|field| field.integer_bits().is_some())
        .then_some(ty)
}

pub(super) fn owner_fields(program: &Program, ty: Ty) -> Check<RecordFields> {
    let cells = record_fields(program, ty)
        .ok_or(OUTSIDE)?
        .iter()
        .map(|&ty| {
            let range = bounds(ty).ok_or(OUTSIDE)?;
            Ok(Some(RecordField { ty, range }))
        })
        .collect::<Check<_>>()?;
    Ok(RecordFields {
        cells,
        whole: false,
        native_mutable: false,
    })
}

pub(super) fn nominal_shape(entry: &[Value], ty: Ty) -> Option<Vec<Ty>> {
    for value in entry {
        if let Value::Slice(slice) = value
            && slice.element == ty
            && let Some(fields) = &slice.record_fields
            && !fields.whole
        {
            return fields
                .cells
                .iter()
                .map(|cell| cell.map(|cell| cell.ty))
                .collect();
        }
    }
    None
}

pub(super) fn store(path: &mut Path, view: &Slice, index: Linear, written: Value) -> Check<()> {
    let Some(fields) = &view.record_fields else {
        return Err(OUTSIDE.into());
    };
    let Value::Record(cells) = written else {
        return Err(OUTSIDE.into());
    };
    let generation = if fields.native_mutable {
        path.record_generation
    } else {
        path.record_owner_epochs
            .get(&view.origin)
            .copied()
            .unwrap_or(0)
    };
    let abstract_borrow = !fields.whole
        && !path.owner_product
        && path.allocations.is_none()
        && !path.record_owner_epochs.contains_key(&view.origin);
    let limit = if fields.native_mutable || abstract_borrow {
        2
    } else {
        1
    };
    if path
        .record_writes
        .iter()
        .filter(|write| write.generation == generation)
        .count()
        >= limit
        || !view.mutable
        || fields.whole && !fields.native_mutable
        || fields.cells.len() != cells.len()
        || fields.cells.iter().any(Option::is_none)
    {
        return Err(OUTSIDE.into());
    }
    if path.record_transposition == Some(view.origin) {
        path.record_transposition = None;
    }
    super::lex::forget_bounds(path, view.origin);
    super::adjacent::forget_writes(path, view.origin, None);
    windows::mark_record_write(path, view.origin, &index);
    if fields.native_mutable
        || abstract_borrow && super::prefixes::tracks_record_prefix(path, view.origin)
    {
        super::prefixes::store_record(path, view.origin, &index, &cells)?;
    }
    path.record_writes.push(Store {
        origin: view.origin,
        index,
        fields: cells,
        native: fields.native_mutable,
        generation,
    });
    Ok(())
}

pub(super) fn forget_points(path: &mut Path, origins: &[usize]) {
    path.record_writes
        .retain(|write| !origins.contains(&write.origin));
}

pub(super) fn written_points(path: &Path, origin: usize) -> impl Iterator<Item = &Linear> {
    written_points_at(path, origin, 0)
}

pub(super) fn single_point(path: &Path) -> Option<&Linear> {
    let [write] = path.record_writes.as_slice() else {
        return None;
    };
    Some(&write.index)
}

pub(super) fn written_points_at(
    path: &Path,
    origin: usize,
    epoch: u32,
) -> impl Iterator<Item = &Linear> {
    path.record_writes
        .iter()
        .filter(move |write| write.origin == origin && write.generation == epoch)
        .map(|write| &write.index)
}

pub(super) fn store_projected_pair(
    path: &mut Path,
    origin: usize,
    index: Linear,
    cell: Linear,
) -> Check<()> {
    if written_points(path, origin).count() == 2 {
        return Err(OUTSIDE.into());
    }
    windows::mark_record_write(path, origin, &index);
    super::prefixes::forget_origin(path, origin);
    super::adjacent::forget_writes(path, origin, None);
    path.record_writes.push(Store {
        origin,
        index,
        fields: vec![cell],
        native: true,
        generation: 0,
    });
    Ok(())
}

pub(super) fn forward(
    path: &Path,
    origin: usize,
    index: &Linear,
    offset: usize,
    generation: u32,
) -> Check<Option<Linear>> {
    for write in path
        .record_writes
        .iter()
        .rev()
        .filter(|write| write.origin == origin && write.generation == generation)
    {
        if windows::direct_equality(path, &write.index, index)? {
            return Ok(Some(write.fields.get(offset).ok_or(OUTSIDE)?.clone()));
        }
        if !windows::separate_points(path, &write.index, index)? {
            let difference = write.index.clone().sub(index.clone())?;
            let opposite = difference.clone().scale(-1)?;
            if !write.native
                || ![difference, opposite].into_iter().any(|row| {
                    row.sub(Linear::constant(1)).is_ok_and(|strict| {
                        super::known_inequality(&path.facts, &strict)
                            || super::covers_difference_chain(&path.facts, &strict)
                    })
                })
            {
                return Err(OUTSIDE.into());
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn frame(
    path: &mut Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
    local: usize,
    index: &Term,
    element: Element,
) -> Check<Conditions> {
    let Some(Value::Slice(view)) = entry.get(local) else {
        return Err(OUTSIDE.into());
    };
    let Element::Record { id, words } = element else {
        return Err(OUTSIDE.into());
    };
    let native = native_view(view);
    if old
        || (Ty::Aggregate { id, words }) != view.element
        || !view.mutable
        || view
            .record_fields
            .as_ref()
            .is_none_or(|fields| fields.whole && !native)
        || path.frame_writes.is_none()
        || native && path.record_generation != 0
        || !native
            && path
                .record_writes
                .iter()
                .filter(|write| write.origin == view.origin)
                .count()
                > 1
    {
        return Err(OUTSIDE.into());
    }
    let target = view
        .offset
        .clone()
        .add(evaluate_term(index, path, entry, old, remaining, roots)?)?;
    if native && written_points(path, view.origin).count() > 1 {
        if !only_points(path, view.origin, &target, &target)? {
            return Err(OUTSIDE.into());
        }
        return Ok(vec![(path.clone(), true)]);
    }
    let Some(write) = path
        .record_writes
        .iter()
        .find(|write| write.origin == view.origin)
    else {
        return Ok(vec![(path.clone(), true)]);
    };
    compare(path.clone(), write.index.clone(), target, Comparison::Equal)
}

pub(super) fn keeps_prefix(
    path: &Path,
    origin: usize,
    start: &Linear,
    count: &Linear,
) -> Check<bool> {
    if path.record_owner_epochs.contains_key(&origin) {
        return Ok(false);
    }
    let mut writes = path
        .record_writes
        .iter()
        .filter(|write| write.origin == origin)
        .peekable();
    if writes.peek().is_none() || windows::direct_equality(path, count, &Linear::constant(0))? {
        return Ok(true);
    }
    let end = start.clone().add(count.clone())?;
    for write in writes {
        let separation = write.index.clone().sub(end.clone())?;
        if !(separation.terms.is_empty() && separation.constant >= 0
            || path.facts.contains(&separation))
        {
            return Ok(false);
        }
    }
    Ok(true)
}

// Bounds from the earlier observation still hold on each untouched
// cell. Check every intervening write and the single possible extension.
pub(super) fn retains_bounded_prefix(
    path: &Path,
    origin: usize,
    extent: (&Linear, &Linear, &Linear),
    field: usize,
    maximum: &Linear,
) -> Check<bool> {
    let (offset, before, after) = extent;
    let knows = |bound: &Linear| {
        known_inequality(&path.facts, bound) || super::covers_difference_chain(&path.facts, bound)
    };
    let writes = || {
        path.record_writes
            .iter()
            .filter(|write| write.origin == origin)
    };
    if !knows(&before.clone().sub(after.clone())?) {
        if !windows::direct_equality(path, &before.clone().add(Linear::constant(1))?, after)? {
            return Ok(false);
        }
        let end = offset.clone().add(before.clone())?;
        let mut appended = false;
        for write in writes() {
            appended |= windows::direct_equality(path, &write.index, &end)?;
        }
        if !appended {
            return Ok(false);
        }
    }
    for write in writes() {
        let range = windows::WriteWindow {
            origin,
            offset: write.index.clone(),
            count: Linear::constant(1),
        };
        if !windows::disjoint_range(path, &range, offset, after)?
            && !knows(
                &maximum
                    .clone()
                    .sub(write.fields.get(field).ok_or(OUTSIDE)?.clone())?,
            )
        {
            return Ok(false);
        }
    }
    Ok(true)
}

#[path = "portable_affine_record_quantified.rs"]
pub(super) mod quantified;

#[path = "portable_affine_record_call.rs"]
pub(super) mod call;

#[allow(clippy::too_many_arguments)]
pub(super) fn storage_range(
    path: &mut Path,
    entry: &[Value],
    old: bool,
    places: (ProofStorage, ProofStorage),
    bounds: (&Term, &Term),
    element: Element,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<bool> {
    let destination = slot_value(places.0.local, path, entry, old || places.0.old)?
        .storage_at(places.0.offset)?;
    let source = slot_value(places.1.local, path, entry, old || places.1.old)?
        .storage_at(places.1.offset)?;
    if destination.origin != source.origin
        || destination.element != element.ty()
        || source.element != element.ty()
    {
        return Err(OUTSIDE.into());
    }
    let start = evaluate_term(bounds.0, path, entry, old, remaining, roots)?;
    let count = evaluate_term(bounds.1, path, entry, old, remaining, roots)?;
    let end = start.clone().add(count.clone())?;
    for bound in [
        start.clone(),
        count.clone(),
        destination.length.sub(end.clone())?,
        source.length.sub(end.clone())?,
    ] {
        record_goal(roots, &path.facts, bound)?;
    }
    if path.record_owner_epochs.contains_key(&source.origin)
        && (old || places.0.old) != (old || places.1.old)
        && !windows::direct_equality(path, &count, &Linear::constant(0))?
    {
        return Err(OUTSIDE.into());
    }
    let Some(write) = path
        .record_writes
        .iter()
        .find(|write| write.origin == source.origin)
    else {
        return Ok(true);
    };
    if (old || places.0.old) == (old || places.1.old)
        || windows::direct_equality(path, &count, &Linear::constant(0))?
    {
        return Ok(true);
    }
    if !known_inequality(&path.facts, &write.index.clone().sub(end)?)
        && !known_inequality(
            &path.facts,
            &start.sub(write.index.clone())?.sub(Linear::constant(1))?,
        )
    {
        return Err(OUTSIDE.into());
    }
    Ok(true)
}

pub(super) fn changed(path: &Path, origin: usize) -> bool {
    path.record_owner_epochs.contains_key(&origin)
        || path.projected_record_havoc.contains(&origin)
        || path
            .record_writes
            .iter()
            .any(|write| write.origin == origin)
}

pub(super) fn count_writes(path: &Path, origin: usize, epoch: u32) -> usize {
    path.record_writes
        .iter()
        .filter(|write| write.origin == origin && write.generation == epoch)
        .count()
}

pub(super) fn keeps_range(
    path: &Path,
    origin: usize,
    epoch: u32,
    after: usize,
    start: &Linear,
    count: &Linear,
) -> Check<bool> {
    for write in path
        .record_writes
        .iter()
        .filter(|write| write.origin == origin && write.generation == epoch)
        .skip(after)
    {
        let changed = windows::WriteWindow {
            origin,
            offset: write.index.clone(),
            count: Linear::constant(1),
        };
        if !windows::disjoint_range(path, &changed, start, count)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn native_frame(path: &Path, view: &Slice) -> Check<()> {
    if !view.mutable
        || !native_view(view)
        || view.offset != Linear::constant(0)
        || path.record_generation != 0
        || !path.source_frames
        || path.frame_writes.is_none()
    {
        return Err(OUTSIDE.into());
    }
    Ok(())
}

pub(super) fn two_point_frame(
    mut path: Path,
    entry: &[Value],
    local: usize,
    first: &Term,
    second: &Term,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let Some(Value::Slice(view)) = entry.get(local) else {
        return Err(OUTSIDE.into());
    };
    native_frame(&path, view)?;
    let first = evaluate_term(first, &mut path, entry, false, remaining, roots)?;
    let second = evaluate_term(second, &mut path, entry, false, remaining, roots)?;
    path.check_index(view, &first, roots)?;
    path.check_index(view, &second, roots)?;
    let holds = only_points(&path, view.origin, &first, &second)?;
    Ok(vec![(path, holds)])
}

pub(super) fn only_points(
    path: &Path,
    origin: usize,
    first: &Linear,
    second: &Linear,
) -> Check<bool> {
    for written in written_points(path, origin) {
        if !windows::direct_equality(path, written, first)?
            && !windows::direct_equality(path, written, second)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn transposition(
    spec: &PairSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if !path.source_frames && path.call_record_generation.is_some() {
        return Err(OUTSIDE.into());
    }
    let Some(Value::Slice(view)) = entry.get(spec.values) else {
        return Err(OUTSIDE.into());
    };
    let fields = view
        .record_fields
        .as_ref()
        .filter(|fields| fields.native_mutable)
        .ok_or(OUTSIDE)?;
    if old
        || spec.value_element.ty() != view.element
        || !fields.whole
        || spec.value_fields.len() != fields.cells.len()
        || spec
            .value_fields
            .iter()
            .enumerate()
            .any(|(lane, &(offset, ty))| {
                lane != offset || fields.field(lane).is_none_or(|cell| cell.ty != ty)
            })
    {
        return Err(OUTSIDE.into());
    }
    let Some([first, second]) = &spec.swap else {
        let holds = permutation_established(&path, view);
        return Ok(vec![(path, holds)]);
    };
    native_frame(&path, view)?;
    let first = evaluate_term(first, &mut path, entry, false, remaining, roots)?;
    let second = evaluate_term(second, &mut path, entry, false, remaining, roots)?;
    if !only_points(&path, view.origin, &first, &second)? {
        return Ok(vec![(path, false)]);
    }
    for &(field, ty) in &spec.value_fields {
        let left = path.read_record_field(view, first.clone(), field, ty, false, roots)?;
        let right = path.read_record_field(view, second.clone(), field, ty, false, roots)?;
        let entry_left = path.read_record_field(view, first.clone(), field, ty, true, roots)?;
        let entry_right = path.read_record_field(view, second.clone(), field, ty, true, roots)?;
        if left != entry_right || right != entry_left {
            return Ok(vec![(path, false)]);
        }
    }
    path.record_transposition = Some(view.origin);
    Ok(vec![(path, true)])
}

pub(super) fn permutation_established(path: &Path, view: &Slice) -> bool {
    view.offset == Linear::constant(0)
        && (path.record_transposition == Some(view.origin)
            || path.record_generation == 0
                && path.frame_writes.is_some()
                && written_points(path, view.origin).next().is_none())
}

// A permutation of an exclusive prefix preserves the multiset of its
// containing view because the typed loan excludes writes to the suffix.
pub(super) fn retain_call_permutation(
    spec: &PairSpec,
    path: &mut Path,
    entry: &[Value],
) -> Check<()> {
    let call = path.record_permutation_call.as_ref().ok_or(OUTSIDE)?;
    let Some(Value::Slice(view)) = entry.get(spec.values) else {
        return Err(OUTSIDE.into());
    };
    if !native_view(view)
        || view.origin != call.origin
        || view.offset != Linear::constant(0)
        || view.length != call.extent
        || spec.value_element.ty() != view.element
    {
        return Err(OUTSIDE.into());
    }
    if call.prior {
        path.record_transposition = Some(call.origin);
    }
    path.prefixes.extend(call.invariants.iter().cloned());
    Ok(())
}

#[derive(Clone)]
pub(super) struct PermutationCall {
    origin: usize,
    extent: Linear,
    pub(super) prefix: bool,
    prior: bool,
    invariants: Vec<super::prefixes::Prefix>,
}

impl PermutationCall {
    pub(super) fn capture(path: &Path, full: &Slice, actual: &Slice) -> Self {
        Self {
            origin: full.origin,
            extent: actual.length.clone(),
            prefix: actual.length != full.length,
            prior: permutation_established(path, full),
            invariants: super::prefixes::permutation_invariants(path, full),
        }
    }
}

// The entry and every back edge are checked by the normal ranked-loop
// evaluator. Only the explicit unconditional invariant is available at
// an arbitrary head; the previous record observations remain invalidated.
pub(super) fn retain_loop_permutation(
    path: &mut Path,
    invariants: &[crate::proof::Predicate],
    entry: &[Value],
) -> Check<()> {
    use crate::proof::Predicate;
    for invariant in invariants {
        if let Predicate::Pairs(spec) = invariant
            && spec.keys.is_none()
            && spec.swap.is_none()
        {
            let Some(Value::Slice(view)) = entry.get(spec.values) else {
                return Err(OUTSIDE.into());
            };
            if !native_view(view)
                || view.element != spec.value_element.ty()
                || path.record_transposition.is_some()
                || view.offset != Linear::constant(0)
            {
                return Err(OUTSIDE.into());
            }
            path.record_transposition = Some(view.origin);
        }
    }
    Ok(())
}
