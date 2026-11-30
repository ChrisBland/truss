// Copyright Bret Taylor

//! Reconstruct an atomic transposition over two nominal pre-layout slices.

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, RecordField, Slice, Ty, Value, Values,
    evaluate_term, limit, record_goal, record_writes, retain_true, windows,
};
use crate::{
    ir::{Element, Function},
    linear::Linear,
    proof::{PairSpec, Predicate, Term},
};
use std::collections::BTreeMap;

#[derive(Clone)]
pub(super) struct PairState {
    lanes: [usize; 2],
    transposed: bool,
    // Each entry identifies the only cells a checked paired call could change.
    prefixes: Vec<(u32, Linear)>,
}

impl PairState {
    pub(super) fn for_function(function: &Function) -> Check<Option<Self>> {
        fn find(predicate: &Predicate, result: usize) -> Option<&PairSpec> {
            match predicate {
                Predicate::Pairs(spec) => Some(spec),
                Predicate::And(left, right) => find(left, result).or_else(|| find(right, result)),
                Predicate::Conditional {
                    condition,
                    then_predicate,
                    ..
                } if matches!(condition.as_ref(), Predicate::Boolean(slot) if *slot == result) => {
                    find(then_predicate, result)
                }
                _ => None,
            }
        }
        let Some(spec) = function
            .proof
            .ensures
            .as_ref()
            .and_then(|(result, predicate)| find(predicate, *result))
        else {
            return Ok(None);
        };
        let Some(keys) = spec.keys else {
            return Ok(None);
        };
        let values = spec.values;
        let lanes = [keys, values];
        if keys == values
            || spec.value_element != Element::Unsigned(64)
            || !spec.value_fields.is_empty()
            || lanes.iter().any(|slot| {
                *slot >= function.parameters
                    || function.locals[*slot]
                        != (Ty::Slice {
                            element: Element::Unsigned(64),
                            mutable: true,
                        })
                    || !function.reads.contains(slot)
                    || !function.proof.writes.contains(slot)
            })
        {
            return Err(OUTSIDE.into());
        }
        Ok(Some(Self {
            lanes,
            transposed: false,
            prefixes: Vec::new(),
        }))
    }

    pub(super) fn keys(&self) -> usize {
        self.lanes[0]
    }
    pub(super) fn contains(&self, origin: usize) -> bool {
        self.lanes.contains(&origin)
    }
    pub(super) fn reset(&mut self) {
        self.transposed = false;
    }
}

pub(super) fn read(
    path: &mut Path,
    view: &Slice,
    relative: Linear,
    old: bool,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Linear> {
    if view.element != Ty::Unsigned(64) {
        return Err(OUTSIDE.into());
    }
    path.check_index(view, &relative, roots)?;
    let index = view.offset.clone().add(relative)?;
    let mut epoch = path.record_epoch(old)?;
    if !old && let Some(value) = record_writes::forward(path, view.origin, &index, 0, epoch)? {
        return Ok(value);
    }
    let pair = path.paired.as_ref().ok_or(OUTSIDE)?;
    for (written_epoch, prefix) in pair.prefixes.iter().rev() {
        if *written_epoch < epoch {
            break;
        }
        if *written_epoch != epoch {
            continue;
        }
        let outside = index.clone().sub(prefix.clone())?;
        if !super::known_inequality(&path.facts, &outside)
            && !super::covers_difference_chain(&path.facts, &outside)
        {
            break;
        }
        epoch -= 1;
    }
    // The payload lane is never observed as a scalar by the source projector.
    // For that lane the symbol identifies an opaque copied entry cell.
    path.observe_field(
        view.origin,
        &index,
        0,
        RecordField {
            ty: Ty::Unsigned(64),
            range: (0, i128::from(u64::MAX)),
        },
        1,
        Some(epoch),
    )
}

pub(super) fn frame(path: &Path, origin: usize, first: &Linear, second: &Linear) -> Check<bool> {
    if path.record_generation != 0
        || !path
            .paired
            .as_ref()
            .is_some_and(|pair| pair.contains(origin))
    {
        return Err(OUTSIDE.into());
    }
    for written in record_writes::written_points(path, origin) {
        if !windows::direct_equality(path, written, first)?
            && !windows::direct_equality(path, written, second)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn evaluate(
    spec: &PairSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let pair = path.paired.as_ref().ok_or(OUTSIDE)?;
    if old || spec.value_element != Element::Unsigned(64) || !spec.value_fields.is_empty() {
        return Err(OUTSIDE.into());
    }
    let lanes = pair.lanes;
    let certified = pair.transposed;
    let keys = entry
        .get(spec.keys.ok_or(OUTSIDE)?)
        .ok_or(OUTSIDE)?
        .clone()
        .slice()?;
    let values = entry.get(spec.values).ok_or(OUTSIDE)?.clone().slice()?;
    if [keys.origin, values.origin] != lanes {
        return Err(OUTSIDE.into());
    }
    let difference = keys.length.clone().sub(values.length.clone())?;
    record_goal(roots, &path.facts, difference.clone())?;
    record_goal(roots, &path.facts, difference.scale(-1)?)?;
    if let Some([first, second]) = &spec.swap {
        let first = evaluate_term(first, &mut path, entry, false, remaining, roots)?;
        let second = evaluate_term(second, &mut path, entry, false, remaining, roots)?;
        for view in [&keys, &values] {
            if !frame(&path, view.origin, &first, &second)? {
                return Err(OUTSIDE.into());
            }
            let left = read(&mut path, view, first.clone(), false, roots)?;
            let right = read(&mut path, view, second.clone(), false, roots)?;
            let entry_left = read(&mut path, view, first.clone(), true, roots)?;
            let entry_right = read(&mut path, view, second.clone(), true, roots)?;
            if left != entry_right || right != entry_left {
                return Err("paired transposition does not preserve the entry cells".into());
            }
        }
        path.paired.as_mut().ok_or(OUTSIDE)?.transposed = true;
    } else if !certified
        && lanes.iter().any(|&origin| {
            record_writes::written_points(&path, origin)
                .next()
                .is_some()
        })
    {
        return Err(OUTSIDE.into());
    }
    Ok(vec![(path, true)])
}

pub(super) fn scalar_frame(
    mut path: Path,
    entry: &[Value],
    local: usize,
    first: &Term,
    second: Option<&Term>,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let first = evaluate_term(first, &mut path, entry, false, remaining, roots)?;
    let second = second
        .map(|endpoint| evaluate_term(endpoint, &mut path, entry, false, remaining, roots))
        .transpose()?;
    let source = entry.get(local).ok_or(OUTSIDE)?.clone().slice()?;
    path.check_index(&source, &first, roots)?;
    if let Some(second) = &second {
        path.check_index(&source, second, roots)?;
    }
    let holds = frame(
        &path,
        source.origin,
        &first,
        second.as_ref().unwrap_or(&first),
    )?;
    Ok(vec![(path, holds)])
}

// Check permutation at the entry and back edge, then assume that exact
// invariant at an arbitrary head after advancing the observation epoch.
pub(super) fn prepare_loop(path: &mut Path, invariants: &[Predicate]) -> Check<()> {
    let pair = path.paired.as_mut().ok_or(OUTSIDE)?;
    let mut clauses = invariants.iter().collect::<Vec<_>>();
    let mut certified = false;
    while let Some(clause) = clauses.pop() {
        match clause {
            Predicate::And(left, right) => clauses.extend([left.as_ref(), right.as_ref()]),
            Predicate::Pairs(spec)
                if spec.keys == Some(pair.lanes[0])
                    && spec.values == pair.lanes[1]
                    && spec.swap.is_none() =>
            {
                certified = true
            }
            _ => {}
        }
    }
    if !certified {
        return Err(OUTSIDE.into());
    }
    pair.transposed = true;
    path.record_generation = path.record_generation.checked_add(1).ok_or(OUTSIDE)?;
    path.has_written = true;
    path.frame_writes = None;
    path.heap_edges.clear();
    let lanes = pair.lanes;
    record_writes::forget_points(path, &lanes);
    super::prefixes::forget_origin(path, lanes[0]);
    super::adjacent::forget_writes(path, lanes[0], None);
    Ok(())
}

// Apply a separately inventoried sibling theorem to the exact two mutable
// views. This first composition profile precedes direct stores, whose entry
// observations are tracked by the point-write overlays.
pub(super) fn apply_call(
    helper: &Function,
    result_fields: Option<&[Ty]>,
    actuals: &[Value],
    mut path: Path,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Values> {
    let receiver = path.paired.as_ref().ok_or(OUTSIDE)?;
    let mutable = !helper.proof.writes.is_empty();
    if !matches!(helper.result, Ty::Unsigned(64) | Ty::Unit) && result_fields.is_none()
        || helper.host_io
        || !helper.proof.terminates
        || !path.record_writes.is_empty()
    {
        return Err(OUTSIDE.into());
    }
    let writing = if mutable {
        let callee = PairState::for_function(helper)?.ok_or(OUTSIDE)?;
        let [key, value] = callee.lanes;
        let keys = actuals.get(key).ok_or(OUTSIDE)?.clone().slice()?;
        let values = actuals.get(value).ok_or(OUTSIDE)?.clone().slice()?;
        if [keys.origin, values.origin] != receiver.lanes
            || path.record_generation != 0 && !receiver.transposed
            || helper.proof.writes.len() != 2
            || keys.offset != Linear::constant(0)
            || values.offset != Linear::constant(0)
        {
            return Err(OUTSIDE.into());
        }
        Some((keys, values))
    } else if helper.reads.is_empty() && result_fields.is_some() {
        if actuals
            .iter()
            .any(|value| !matches!(value, Value::Scalar(_)))
        {
            return Err(OUTSIDE.into());
        }
        None
    } else {
        let [key] = helper.reads.as_slice() else {
            return Err(OUTSIDE.into());
        };
        let keys = actuals.get(*key).ok_or(OUTSIDE)?.clone().slice()?;
        if keys.origin != receiver.keys()
            || keys.mutable
            || keys.offset != Linear::constant(0)
            || helper.locals.get(*key)
                != Some(&Ty::Slice {
                    element: Element::Unsigned(64),
                    mutable: false,
                })
        {
            return Err(OUTSIDE.into());
        }
        None
    };
    let (result_slot, ensures) = helper.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    let caller = std::mem::replace(&mut path.values, vec![None; helper.locals.len()]);
    for (slot, value) in actuals.iter().enumerate() {
        path.values[slot] = Some(value.clone());
    }
    let mut paths = vec![path];
    for requirement in &helper.proof.requires {
        let mut accepted = Vec::new();
        for path in paths {
            accepted.extend(retain_true(
                requirement,
                path,
                actuals,
                false,
                true,
                remaining,
                roots,
            )?);
        }
        paths = limit(accepted)?;
    }
    let mut returned = Vec::new();
    for mut path in paths {
        path.source_frames = false;
        path.call_record_generation = Some(path.record_generation);
        if let Some((keys, values)) = &writing {
            let entry_keys = caller
                .get(keys.origin)
                .and_then(|value| value.clone())
                .ok_or(OUTSIDE)?
                .slice()?;
            let entry_values = caller
                .get(values.origin)
                .and_then(|value| value.clone())
                .ok_or(OUTSIDE)?
                .slice()?;
            // Full reborrows retain their original proof inventory. A prefix
            // call must establish the same extent before transporting its pair permutation.
            let prefix = keys.length != entry_keys.length || values.length != entry_values.length;
            if prefix && !windows::direct_equality(&path, &keys.length, &values.length)? {
                return Err(OUTSIDE.into());
            }
            path.record_generation = path.record_generation.checked_add(1).ok_or(OUTSIDE)?;
            path.has_written = true;
            path.frame_writes = None;
            path.heap_edges.clear();
            let pair = path.paired.as_mut().ok_or(OUTSIDE)?;
            pair.transposed = true;
            if prefix {
                pair.prefixes
                    .push((path.record_generation, keys.length.clone()));
            }
            let origin = pair.keys();
            super::prefixes::forget_origin(&mut path, origin);
            super::adjacent::forget_writes(&mut path, origin, prefix.then_some(&keys.length));
        }
        let result = if let Some(fields) = result_fields {
            Value::Record(
                fields
                    .iter()
                    .map(|&ty| path.fresh(ty))
                    .collect::<Check<_>>()?,
            )
        } else if helper.result == Ty::Unit {
            Value::Scalar(Linear::constant(0))
        } else {
            Value::Scalar(path.fresh(Ty::Unsigned(64))?)
        };
        path.values[*result_slot] = Some(result.clone());
        for mut path in retain_true(ensures, path, actuals, false, false, remaining, roots)? {
            path.values = caller.clone();
            path.source_frames = true;
            path.call_record_generation = None;
            returned.push((path, result.clone()));
        }
    }
    limit(returned)
}
