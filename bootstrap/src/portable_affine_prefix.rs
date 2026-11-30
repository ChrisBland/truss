// Copyright Bret Taylor

//! Universal comparisons over indexed views, with write-scoped equality facts.

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Slice, Value, compare, evaluate_term,
    record_goal, slot_value, windows,
};
use crate::{
    ir::Ty,
    linear::Linear,
    proof::{Comparison, PrefixProjection, PrefixRhs, PrefixSpec, Term},
};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
struct ByteDomain([u64; 4]);

impl ByteDomain {
    fn comparison(op: Comparison, key: &Linear) -> Option<Self> {
        if !key.terms.is_empty() {
            return None;
        }
        let below = key.constant.clamp(0, 256) as usize;
        let through = key.constant.saturating_add(1).clamp(0, 256) as usize;
        Some(Self(std::array::from_fn(|word| {
            let mask = |count: usize| {
                let bits = count.saturating_sub(64 * word);
                if bits >= 64 {
                    u64::MAX
                } else {
                    (1u64 << bits) - 1
                }
            };
            let lt = mask(below);
            let le = mask(through);
            match op {
                Comparison::Equal => le & !lt,
                Comparison::NotEqual => !(le & !lt),
                Comparison::Less => lt,
                Comparison::LessEqual => le,
                Comparison::Greater => !le,
                Comparison::GreaterEqual => !lt,
            }
        })))
    }

    fn implies(self, wanted: Self) -> bool {
        self.0
            .into_iter()
            .zip(wanted.0)
            .all(|(known, wanted)| known & !wanted == 0)
    }

    fn intersect(&mut self, other: Self) {
        for (bits, allowed) in self.0.iter_mut().zip(other.0) {
            *bits &= allowed;
        }
    }
}

#[derive(Clone)]
pub(super) struct Prefix {
    origin: usize,
    offset: Linear,
    count: Linear,
    comparison: Comparison,
    right: Linear,
    index_bound: bool,
    zero_fill: bool,
    field: Option<usize>,
    companion: Option<usize>,
    mutable: bool,
    entry_record: bool,
    domain: Option<ByteDomain>,
}

pub(super) fn record_zero_bound(path: &Path, view: &Slice, field: usize) -> Check<bool> {
    let zero = Linear::constant(0);
    if windows::direct_equality(path, &view.length, &zero)? {
        return Ok(true);
    }
    for fact in &path.prefixes {
        if fact.origin == view.origin
            && fact.field == Some(field)
            && fact.companion.is_none()
            && !fact.entry_record
            && !fact.index_bound
            && matches!(fact.comparison, Comparison::LessEqual | Comparison::Equal)
            && windows::direct_equality(path, &fact.offset, &view.offset)?
            && windows::direct_equality(path, &fact.count, &view.length)?
            && windows::direct_equality(path, &fact.right, &zero)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(super) fn retain_record_exclusion(
    path: &mut Path,
    view: &Slice,
    field: usize,
    count: &Linear,
    key: &Linear,
) -> Check<()> {
    if view.mutable
        || !path.immutable_slices.contains(&view.origin)
        || view
            .record_fields
            .as_ref()
            .and_then(|fields| fields.field(field))
            .is_none_or(|cell| cell.ty != Ty::Unsigned(64))
    {
        return Err(OUTSIDE.into());
    }
    let exclusion = Prefix {
        origin: view.origin,
        offset: view.offset.clone(),
        count: count.clone(),
        comparison: Comparison::NotEqual,
        right: key.clone(),
        index_bound: false,
        zero_fill: false,
        field: Some(field),
        companion: None,
        mutable: false,
        entry_record: false,
        domain: None,
    };
    if !established(path, &exclusion, true)? {
        path.prefixes.push(exclusion);
    }
    Ok(())
}

pub(super) fn retain_chain_bounds(
    path: &mut Path,
    view: &Slice,
    head: usize,
    next: usize,
    used: &Linear,
) -> Check<()> {
    if view.mutable || !path.immutable_slices.contains(&view.origin) {
        return Err(OUTSIDE.into());
    }
    for (field, count, right, index_bound) in [
        (head, view.length.clone(), used.clone(), false),
        (next, used.clone(), Linear::constant(0), true),
    ] {
        if view
            .record_fields
            .as_ref()
            .and_then(|fields| fields.field(field))
            .is_none_or(|cell| cell.ty != Ty::Unsigned(64))
        {
            return Err(OUTSIDE.into());
        }
        let bound = Prefix {
            origin: view.origin,
            offset: view.offset.clone(),
            count,
            comparison: Comparison::LessEqual,
            right,
            index_bound,
            zero_fill: false,
            field: Some(field),
            companion: None,
            mutable: false,
            entry_record: false,
            domain: None,
        };
        if !established(path, &bound, true)? {
            path.prefixes.push(bound);
        }
    }
    Ok(())
}

// A checked read-only call can observe the entry owner only while that exact
// view still has its original contents. Keep this fact apart from live cells.
pub(super) fn is_entry_owner_view(
    spec: &PrefixSpec,
    path: &Path,
    entry: &[Value],
    old: bool,
) -> Check<bool> {
    if !matches!(spec.projection, PrefixProjection::Record { .. })
        || spec.storage_offset.is_some() && !path.scoped_owner
        || spec.shift.is_some()
        || spec.witness.is_some()
    {
        return Ok(false);
    }
    let binding = slot_value(spec.local, path, entry, old || spec.entry)?;
    let view = match binding {
        Value::Storage(owner)
            if path.call_record_generation.is_none() && (old || spec.entry)
                || path.scoped_owner
                    && spec.comparison == Comparison::NotEqual
                    && !super::record_writes::changed(path, owner.origin) =>
        {
            owner.view()
        }
        value @ Value::OwnedStorage { .. }
            if path.scoped_owner
                && path.call_record_generation.is_none()
                && (old || spec.entry || spec.comparison == Comparison::NotEqual) =>
        {
            let view = value.storage_view(spec.storage_offset)?;
            if !(old
                || spec.entry
                || spec.comparison == Comparison::NotEqual
                    && !super::record_writes::changed(path, view.origin))
            {
                return Ok(false);
            }
            view
        }
        Value::Slice(view)
            if !view.mutable
                && path.call_record_generation.is_some()
                && path.record_generation == 0
                && path.record_writes.is_empty() =>
        {
            view
        }
        _ => return Ok(false),
    };
    let Some(length) = path.entry_record_owners.get(&view.origin) else {
        return Ok(false);
    };
    Ok(view.offset == Linear::constant(0) && windows::direct_equality(path, &view.length, length)?)
}

pub(super) fn immutable_call_record_view(
    spec: &PrefixSpec,
    path: &Path,
    entry: &[Value],
) -> Check<bool> {
    if !matches!(spec.projection, PrefixProjection::Record { .. })
        || !matches!(spec.rhs, PrefixRhs::Fixed(_))
        || spec.storage_offset.is_some()
        || spec.shift.is_some()
        || spec.witness.is_some()
        || spec.entry
        || spec.lower.is_some()
        || spec.excluded.is_some()
        || spec.mask.is_some()
    {
        return Ok(false);
    }
    let Value::Slice(view) = slot_value(spec.local, path, entry, false)? else {
        return Ok(false);
    };
    Ok(!view.mutable && path.immutable_slices.contains(&view.origin))
}

pub(super) fn retained_record_bound(
    path: &Path,
    view: &Slice,
    field: usize,
    comparison: Comparison,
    count: &Linear,
    right: &Linear,
) -> Check<bool> {
    let entry_record = path.scoped_owner
        && view.offset == Linear::constant(0)
        && path
            .entry_record_owners
            .get(&view.origin)
            .is_some_and(|length| *length == view.length);
    if !entry_record && (view.mutable || !path.immutable_slices.contains(&view.origin)) {
        return Ok(false);
    }
    let goal = Prefix {
        origin: view.origin,
        offset: view.offset.clone(),
        count: count.clone(),
        comparison,
        right: right.clone(),
        index_bound: false,
        zero_fill: false,
        field: Some(field),
        companion: None,
        mutable: false,
        entry_record,
        domain: None,
    };
    established(path, &goal, true)
}

pub(super) fn evaluate(
    spec: &PrefixSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let index_bound = matches!(spec.rhs, PrefixRhs::Index);
    if !index_bound && !matches!(spec.rhs, PrefixRhs::Fixed(_)) {
        return Err(OUTSIDE.into());
    }
    if spec.lower.is_some() || spec.excluded.is_some() || spec.mask.is_some() {
        return Err(OUTSIDE.into());
    }
    let binding = slot_value(spec.local, &path, entry, old || spec.entry)?;
    let owned_record = matches!(spec.projection, PrefixProjection::Record { .. })
        && (spec.storage_offset.is_some() || matches!(&binding, Value::Storage(_)));
    let word_owner = matches!(spec.projection, PrefixProjection::Integer(ty @ Ty::Unsigned(16 | 32 | 64))
        if binding.clone().storage_at(spec.storage_offset).is_ok_and(|owner| owner.element == ty));
    let entry_record = is_entry_owner_view(spec, &path, entry, old)?;
    let mut slice = if owned_record || word_owner {
        if spec.storage_offset.is_some() && (old || spec.entry) && !entry_record {
            return Err(OUTSIDE.into());
        }
        binding.storage_at(spec.storage_offset)?.view()
    } else if spec.storage_offset.is_none() {
        binding.slice()?
    } else {
        return Err(OUTSIDE.into());
    };
    if entry_record {
        slice.mutable = false;
    }
    if (old || spec.entry) && path.projected_record_havoc.contains(&slice.origin) {
        return Err(OUTSIDE.into());
    }
    let scoped_record_loan = path.scoped_owner
        && !path.source_frames
        && super::record_writes::projected_view(&slice)
        && path.record_owner_epochs.contains_key(&slice.origin);
    let native_mutable = scoped_record_loan
        || slice
            .record_fields
            .as_ref()
            .is_some_and(|fields| fields.native_mutable);
    let immutable_record = !slice.mutable
        && slice.record_fields.is_some()
        && path.immutable_slices.contains(&slice.origin);
    let paired = path
        .paired
        .as_ref()
        .is_some_and(|pair| pair.keys() == slice.origin)
        && matches!(spec.projection, PrefixProjection::Integer(Ty::Unsigned(64)))
        && !matches!(spec.comparison, Comparison::Equal | Comparison::NotEqual)
        && !old
        && !spec.entry;
    let companion = if let PrefixProjection::RecordPair {
        record,
        first,
        second,
        difference,
    } = spec.projection
    {
        let fields = slice.record_fields.as_ref().ok_or(OUTSIDE)?;
        let observed =
            native_mutable || !slice.mutable && path.immutable_slices.contains(&slice.origin);
        if old
            || spec.entry
            || !observed
            || slice.element != record
            || difference
            || spec.comparison != Comparison::LessEqual
            || fields
                .field(first.0)
                .is_none_or(|cell| cell.ty != first.1 || first.1 != Ty::Unsigned(64))
            || fields
                .field(second.0)
                .is_none_or(|cell| cell.ty != second.1 || second.1 != Ty::Unsigned(64))
        {
            return Err(OUTSIDE.into());
        }
        Some(second.0)
    } else {
        None
    };
    let readonly_word = !slice.mutable
        && path.immutable_slices.contains(&slice.origin)
        && matches!(
            spec.projection,
            PrefixProjection::Integer(Ty::Unsigned(16 | 32 | 64))
        );
    if native_mutable && (old || spec.entry)
        || spec.witness.is_some()
            && (!readonly_word
                && ((!native_mutable
                    && !immutable_record
                    && !owned_record
                    && !paired
                    && companion.is_none())
                    || spec.shift.is_some())
                || old
                || spec.entry
                || matches!(spec.comparison, Comparison::Equal | Comparison::NotEqual))
    {
        return Err(OUTSIDE.into());
    }
    let local_backing =
        (super::LITERAL_ORIGIN..super::LITERAL_ORIGIN + super::VIEW_LIMIT).contains(&slice.origin);
    let tracked_word = super::scalar_write::tracked(&path, slice.origin, slice.element);
    let mutable = (!paired && (slice.mutable || tracked_word) || local_backing)
        && matches!(spec.projection, PrefixProjection::Integer(_));
    let owned_word_loan = tracked_word && super::storage_primitives::fresh_origin(slice.origin);
    let comparison = if (word_owner || owned_word_loan)
        && spec.comparison == Comparison::LessEqual
        && matches!(&spec.rhs, PrefixRhs::Fixed(Term::Constant(0)))
    {
        Comparison::Equal
    } else {
        spec.comparison
    };
    let framed_word =
        tracked_word && matches!(comparison, Comparison::LessEqual | Comparison::Greater);
    let entry_word = framed_word && !super::storage_primitives::fresh_origin(slice.origin);
    if mutable {
        if old
            || spec.entry
            || comparison != Comparison::Equal && !framed_word
            || !word_owner && !framed_word && !matches!(slice.element, Ty::Unsigned(8 | 64))
        {
            return Err(OUTSIDE.into());
        }
    } else if slice.origin >= super::LITERAL_ORIGIN
        || slice.mutable
            && !paired
            && !native_mutable
            && slice
                .record_fields
                .as_ref()
                .is_none_or(|fields| fields.whole)
    {
        return Err(OUTSIDE.into());
    }
    let field = match &spec.projection {
        PrefixProjection::Integer(ty) if slice.element == *ty => None,
        PrefixProjection::Record { record, offset, ty }
            if (owned_record || spec.local < entry.len())
                && slice.element == *record
                && slice
                    .record_fields
                    .as_ref()
                    .and_then(|fields| fields.field(*offset))
                    .map(|cell| cell.ty)
                    == Some(*ty) =>
        {
            Some(*offset)
        }
        PrefixProjection::RecordPair { first, .. } if companion.is_some() => Some(first.0),
        _ => return Err(OUTSIDE.into()),
    };
    let projected = super::record_writes::projected_view(&slice);
    let zero_fill = (projected || native_mutable)
        && !old
        && !spec.entry
        && spec.shift.is_none()
        && comparison == Comparison::LessEqual
        && matches!(
            spec.projection,
            PrefixProjection::Record {
                ty: Ty::Unsigned(64),
                ..
            }
        )
        && matches!(spec.rhs, PrefixRhs::Fixed(Term::Constant(0)))
        && slice.offset == Linear::constant(0);
    if index_bound
        && (field.is_none()
            || companion.is_some()
            || !(native_mutable || projected || immutable_record)
            || old
            || spec.entry
            || spec.shift.is_some()
            || spec.comparison != Comparison::LessEqual
            || slice.offset != Linear::constant(0))
    {
        return Err(OUTSIDE.into());
    }
    let count = evaluate_term(&spec.bound, &mut path, entry, old, remaining, roots)?;
    let mut outcomes = Vec::new();
    // A bounded universal ranges over natural indices. Its body need not be
    // evaluated on a path where there are no indices in range.
    let domains = if super::known_inequality(&path.facts, &count.clone().scale(-1)?) {
        vec![(path, false)]
    } else if super::known_inequality(&path.facts, &count) {
        vec![(path, true)]
    } else {
        compare(
            path,
            count.clone(),
            Linear::constant(0),
            Comparison::Greater,
        )?
    };
    for (mut path, nonempty) in domains {
        if !nonempty {
            if (index_bound || zero_fill) && spec.witness.is_none() {
                let zero = Prefix {
                    origin: slice.origin,
                    offset: Linear::constant(0),
                    count: Linear::constant(0),
                    comparison: Comparison::LessEqual,
                    right: Linear::constant(0),
                    index_bound,
                    zero_fill,
                    field,
                    companion: None,
                    mutable: true,
                    entry_record: false,
                    domain: None,
                };
                if !path.prefixes.iter().any(|fact| {
                    fact.index_bound == zero.index_bound
                        && fact.zero_fill == zero.zero_fill
                        && fact.origin == zero.origin
                        && fact.field == zero.field
                        && fact.count == zero.count
                }) {
                    path.prefixes.push(zero);
                }
            }
            outcomes.push((path, spec.witness.is_none()));
            continue;
        }
        let shift = match &spec.shift {
            Some(shift) => evaluate_term(shift, &mut path, entry, old, remaining, roots)?,
            None => Linear::constant(0),
        };
        let right = match &spec.rhs {
            PrefixRhs::Fixed(right) => {
                evaluate_term(right, &mut path, entry, old, remaining, roots)?
            }
            PrefixRhs::Index => Linear::constant(0),
            _ => return Err(OUTSIDE.into()),
        };
        if spec.shift.is_some() {
            record_goal(roots, &path.facts, shift.clone())?;
        }
        record_goal(
            roots,
            &path.facts,
            slice
                .length
                .clone()
                .sub(shift.clone())?
                .sub(count.clone())?,
        )?;
        let domain = if field.is_none() && slice.element == Ty::Unsigned(8) {
            ByteDomain::comparison(spec.comparison, &right)
        } else {
            None
        };
        let goal = Prefix {
            origin: slice.origin,
            offset: slice.offset.clone().add(shift)?,
            count: count.clone(),
            comparison,
            right,
            index_bound,
            zero_fill,
            field,
            companion,
            mutable: mutable || native_mutable || projected && (index_bound || zero_fill),
            entry_record,
            domain,
        };
        if let Some(witness) = &spec.witness {
            let witness = evaluate_term(witness, &mut path, entry, old, remaining, roots)?;
            record_goal(roots, &path.facts, witness.clone())?;
            record_goal(
                roots,
                &path.facts,
                goal.count
                    .clone()
                    .sub(witness.clone())?
                    .sub(Linear::constant(1))?,
            )?;
            if !established(&path, &goal, !old && !spec.entry)?
                || owned_record
                    && !super::record_writes::keeps_prefix(
                        &path,
                        goal.origin,
                        &goal.offset,
                        &goal.count,
                    )?
            {
                return Err(OUTSIDE.into());
            }
            let right = if index_bound {
                witness.clone()
            } else {
                goal.right
            };
            let relative = goal
                .offset
                .clone()
                .sub(slice.offset.clone())?
                .add(witness)?;
            let value = if paired || readonly_word {
                path.read(slice.clone(), relative, slice.element, false, roots)?
            } else if let Some(second) = companion {
                let first = path.read_record_field(
                    &slice,
                    relative.clone(),
                    field.ok_or(OUTSIDE)?,
                    Ty::Unsigned(64),
                    false,
                    roots,
                )?;
                let second = path.read_record_field(
                    &slice,
                    relative,
                    second,
                    Ty::Unsigned(64),
                    false,
                    roots,
                )?;
                first.add(second)?
            } else {
                let PrefixProjection::Record { offset, ty, .. } = &spec.projection else {
                    return Err(OUTSIDE.into());
                };
                path.read_record_field(&slice, relative, *offset, *ty, false, roots)?
            };
            outcomes.extend(
                compare(path, value, right, goal.comparison)?
                    .into_iter()
                    .filter_map(|(path, holds)| holds.then_some((path, true))),
            );
            continue;
        }
        if native_mutable
            && !index_bound
            && companion.is_none()
            && let Some(cell) = field.and_then(|offset| slice.record_fields.as_ref()?.field(offset))
            && let Some(bound) = match goal.comparison {
                Comparison::Less => goal
                    .right
                    .clone()
                    .sub(Linear::constant(cell.range.1 + 1))
                    .ok(),
                Comparison::LessEqual => {
                    goal.right.clone().sub(Linear::constant(cell.range.1)).ok()
                }
                Comparison::Greater => Linear::constant(cell.range.0 - 1)
                    .sub(goal.right.clone())
                    .ok(),
                Comparison::GreaterEqual => {
                    Linear::constant(cell.range.0).sub(goal.right.clone()).ok()
                }
                _ => None,
            }
            && super::known_inequality(&path.facts, &bound)
        {
            outcomes.push((path, true));
            continue;
        }
        if owned_record && !old && !spec.entry && owned_prefix_known(&path, &goal)? {
            outcomes.push((path, true));
            continue;
        }
        if path.scoped_owner
            && !old
            && !spec.entry
            && goal.comparison == Comparison::LessEqual
            && goal.offset == Linear::constant(0)
            && goal.companion.is_none()
            && let Some(field) = goal.field
            && super::chain::known_bucket_bound(
                &path,
                &slice,
                field,
                &goal.count,
                (!goal.index_bound).then_some(&goal.right),
            )?
        {
            outcomes.push((path, true));
            continue;
        }
        if field.is_some()
            && !native_mutable
            && !index_bound
            && !zero_fill
            && !entry_record
            && !(path.source_frames && (old || spec.entry))
            && !super::record_writes::keeps_prefix(&path, goal.origin, &goal.offset, &goal.count)?
        {
            return Err(OUTSIDE.into());
        }
        if entry_word && path.source_frames && word_bound_after_point(&path, &goal)? {
            outcomes.push((path, true));
            continue;
        }
        if established(&path, &goal, !old && !spec.entry)?
            || !native_mutable
                && spec.shift.is_some()
                && (observed(&path, &goal)? || adjacent_bytes(&path, &goal)?)
        {
            outcomes.push((path, true));
            continue;
        }
        if mutable
            && matches!(
                goal.comparison,
                Comparison::Equal | Comparison::LessEqual | Comparison::GreaterEqual
            )
            && let Some(initializer) = path.uniform_arrays.get(&goal.origin)
            && windows::direct_equality(&path, initializer, &goal.right)?
        {
            outcomes.push((path, true));
            continue;
        }
        if mutable && mutable_subset(&mut path, &goal, roots)? {
            outcomes.push((path, true));
            continue;
        }
        let mut holds = path.clone();
        if entry_word && path.frame_writes.as_ref().is_some_and(Vec::is_empty) {
            holds.prefixes.push(Prefix {
                mutable: false,
                entry_record: true,
                ..goal.clone()
            });
        }
        let previous = holds.prefixes.iter_mut().find(|prefix| {
            prefix.origin == goal.origin
                && prefix.offset == goal.offset
                && prefix.count == goal.count
                && prefix.mutable == goal.mutable
                && prefix.domain.is_some()
        });
        if let Some(domain) = goal.domain
            && let Some(previous) = previous.and_then(|prefix| prefix.domain.as_mut())
        {
            previous.intersect(domain);
        } else {
            holds.prefixes.push(goal);
        }
        outcomes.extend([(holds, true), (path, false)]);
    }
    Ok(outcomes)
}

// Keep a typed bound after an exact point replacement. Both sides
// still need independently checked equality to the full entry sequence.
fn word_bound_after_point(path: &Path, wanted: &Prefix) -> Check<bool> {
    let upper = wanted.comparison == Comparison::LessEqual;
    let knows = |row: &Linear| super::known_inequality(&path.facts, row);
    let end = wanted.offset.clone().add(wanted.count.clone())?;
    for prior in &path.prefixes {
        if prior.origin != wanted.origin
            || prior.field.is_some()
            || !prior.entry_record
            || prior.comparison != wanted.comparison
            || !(if upper {
                knows(&wanted.right.clone().sub(prior.right.clone())?)
            } else {
                knows(&prior.right.clone().sub(wanted.right.clone())?)
            })
            || !knows(&wanted.offset.clone().sub(prior.offset.clone())?)
            || !knows(
                &prior
                    .offset
                    .clone()
                    .add(prior.count.clone())?
                    .sub(end.clone())?,
            )
        {
            continue;
        }
        if windows::word_frame_known(path, wanted.origin, &wanted.offset, &wanted.count)? {
            return Ok(true);
        }
        for ((origin, index), value) in &path.reads {
            if *origin != wanted.origin
                || !(if upper {
                    knows(&wanted.right.clone().sub(value.clone())?)
                } else {
                    knows(
                        &value
                            .clone()
                            .sub(wanted.right.clone())?
                            .sub(Linear::constant(1))?,
                    )
                })
            {
                continue;
            }
            let before = index.clone().sub(wanted.offset.clone())?;
            let after = index.clone().add(Linear::constant(1))?;
            let remaining = end.clone().sub(after.clone())?;
            if knows(&before)
                && knows(&remaining)
                && windows::word_frame_known(path, wanted.origin, &wanted.offset, &before)?
                && windows::word_frame_known(path, wanted.origin, &after, &remaining)?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

// The prior prefix covers the unchanged cells. A checked record write can
// replace a covered cell or extend the prefix by exactly one initialized cell.
fn owned_prefix_known(path: &Path, goal: &Prefix) -> Check<bool> {
    let (Some(field), Comparison::LessEqual) = (goal.field, goal.comparison) else {
        return Ok(false);
    };
    if goal.index_bound {
        return Ok(false);
    }
    let knows = |bound: &Linear| {
        super::known_inequality(&path.facts, bound)
            || super::covers_difference_chain(&path.facts, bound)
    };
    for earlier in &path.prefixes {
        if earlier.origin == goal.origin
            && earlier.field == goal.field
            && earlier.companion == goal.companion
            && !earlier.entry_record
            && !earlier.index_bound
            && earlier.comparison == Comparison::LessEqual
            && windows::direct_equality(path, &earlier.offset, &goal.offset)?
            && knows(&goal.right.clone().sub(earlier.right.clone())?)
            && super::record_writes::retains_bounded_prefix(
                path,
                goal.origin,
                (&goal.offset, &earlier.count, &goal.count),
                field,
                &goal.right,
            )?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn read_observation<'a>(
    path: &'a Path,
    goal: &Prefix,
    position: Linear,
) -> Check<Option<&'a Linear>> {
    if goal.companion.is_some() {
        return Ok(None);
    }
    if let Some(field) = goal.field {
        for ((origin, generation, at), fields) in &path.record_reads {
            if *origin == goal.origin
                && *generation == 0
                && windows::direct_equality(path, at, &position)?
                && let Some(value) = fields.get(field).and_then(Option::as_ref)
            {
                return Ok(Some(value));
            }
        }
    } else {
        if let Some(value) = path.reads.get(&(goal.origin, position.clone())) {
            return Ok(Some(value));
        }
        for ((origin, at), value) in &path.reads {
            if *origin == goal.origin && windows::direct_equality(path, at, &position)? {
                return Ok(Some(value));
            }
        }
    }
    Ok(None)
}

fn observed(path: &Path, goal: &Prefix) -> Check<bool> {
    let observations = if goal.field.is_some() {
        path.record_reads.len()
    } else {
        path.reads.len()
    };
    for index in 0..observations as i128 {
        let position = goal.offset.clone().add(Linear::constant(index))?;
        let Some(value) = read_observation(path, goal, position)? else {
            return Ok(false);
        };
        if compare(
            path.clone(),
            value.clone(),
            goal.right.clone(),
            goal.comparison,
        )?
        .iter()
        .any(|(_, holds)| !*holds)
        {
            return Ok(false);
        }
        if windows::direct_equality(path, &goal.count, &Linear::constant(index + 1))? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn established(path: &Path, goal: &Prefix, current: bool) -> Check<bool> {
    if windows::direct_equality(path, &goal.count, &Linear::constant(0))? {
        return Ok(true);
    }
    let previous = goal.count.clone().sub(Linear::constant(1))?;
    let point = goal.offset.clone().add(previous.clone())?;
    let native_mutable = goal.mutable && goal.field.is_some();
    if !native_mutable
        && windows::direct_equality(path, &goal.count, &Linear::constant(1))?
        && let Some(value) = read_observation(path, goal, goal.offset.clone())?
        && compare(
            path.clone(),
            value.clone(),
            goal.right.clone(),
            goal.comparison,
        )?
        .iter()
        .all(|(_, holds)| *holds)
    {
        return Ok(true);
    }
    for prior in &path.prefixes {
        if prior.origin != goal.origin
            || prior.field != goal.field
            || prior.companion != goal.companion
            || prior.mutable != goal.mutable && !(current && (prior.zero_fill || goal.zero_fill))
            || prior.entry_record != goal.entry_record
            || prior.index_bound != goal.index_bound
            || !windows::direct_equality(path, &prior.offset, &goal.offset)?
        {
            continue;
        }
        let subset = prior
            .domain
            .zip(goal.domain)
            .is_some_and(|(known, wanted)| known.implies(wanted));
        if !subset
            && (prior.comparison != goal.comparison
                || !windows::direct_equality(path, &prior.right, &goal.right)?)
        {
            continue;
        }
        if windows::direct_equality(path, &prior.count, &goal.count)? {
            return Ok(true);
        }
        if (goal.index_bound || goal.companion.is_some())
            && super::known_inequality(&path.facts, &prior.count.clone().sub(goal.count.clone())?)
        {
            return Ok(true);
        }
        if !native_mutable
            && windows::direct_equality(path, &prior.count, &previous)?
            && let Some(value) = read_observation(path, goal, point.clone())?
            && compare(
                path.clone(),
                value.clone(),
                goal.right.clone(),
                goal.comparison,
            )?
            .iter()
            .all(|(_, holds)| *holds)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn adjacent_bytes(path: &Path, goal: &Prefix) -> Check<bool> {
    let Some(domain) = goal.domain else {
        return Ok(false);
    };
    if path.prefixes.is_empty() {
        return Ok(false);
    }
    let end = goal.offset.clone().add(goal.count.clone())?;
    let mut reached = vec![goal.offset.clone()];
    let mut index = 0;
    while let Some(point) = reached.get(index).cloned() {
        if windows::direct_equality(path, &point, &end)? {
            return Ok(true);
        }
        index += 1;
        for prior in &path.prefixes {
            if prior.origin == goal.origin
                && prior.mutable == goal.mutable
                && prior.domain.is_some_and(|known| known.implies(domain))
                && windows::direct_equality(path, &point, &prior.offset)?
            {
                let next = prior.offset.clone().add(prior.count.clone())?;
                if !reached.contains(&next) {
                    reached.push(next);
                }
            }
        }
        if let Some(value) = read_observation(path, goal, point.clone())?
            && compare(
                path.clone(),
                value.clone(),
                goal.right.clone(),
                goal.comparison,
            )?
            .iter()
            .all(|(_, holds)| *holds)
        {
            let next = point.add(Linear::constant(1))?;
            if !reached.contains(&next) {
                reached.push(next);
            }
        }
    }
    Ok(false)
}

// Mutable facts refer to the current backing. A shorter range is derived
// from a known start and a checked extent, and is saved so a disjoint call
// can preserve it even when a larger fact crosses the call's write range.
fn mutable_subset(
    path: &mut Path,
    goal: &Prefix,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<bool> {
    for prior in &path.prefixes {
        let same_predicate = prior.comparison == goal.comparison
            || prior.comparison == Comparison::Equal
                && matches!(
                    goal.comparison,
                    Comparison::LessEqual | Comparison::GreaterEqual
                );
        if prior.mutable
            && !prior.index_bound
            && !goal.index_bound
            && prior.field == goal.field
            && prior.companion == goal.companion
            && prior.zero_fill == goal.zero_fill
            && prior.entry_record == goal.entry_record
            && prior.origin == goal.origin
            && same_predicate
            && windows::direct_equality(path, &prior.right, &goal.right)?
            && windows::direct_equality(path, &prior.offset, &goal.offset)?
        {
            let available = prior.count.clone().sub(goal.count.clone())?;
            record_goal(roots, &path.facts, available)?;
            path.prefixes.push(goal.clone());
            return Ok(true);
        }
    }
    Ok(false)
}

pub(super) fn tracks_writable_backing(path: &Path, origin: usize) -> bool {
    path.prefixes
        .iter()
        .any(|prefix| prefix.mutable && prefix.origin == origin)
}

pub(super) fn forget_origin(path: &mut Path, origin: usize) {
    path.prefixes.retain(|prefix| prefix.origin != origin);
}

pub(super) fn forget(path: &mut Path, origin: usize) {
    path.prefixes
        .retain(|prefix| !prefix.mutable || prefix.origin != origin);
}

pub(super) fn tracks_record_prefix(path: &Path, origin: usize) -> bool {
    path.prefixes
        .iter()
        .any(|fact| fact.origin == origin && (fact.index_bound || fact.zero_fill))
}

pub(super) fn store_record(
    path: &mut Path,
    origin: usize,
    index: &Linear,
    values: &[Linear],
) -> Check<()> {
    let range = windows::WriteWindow {
        origin,
        offset: index.clone(),
        count: Linear::constant(1),
    };
    let indexed_backing = tracks_record_prefix(path, origin);
    for mut fact in std::mem::take(&mut path.prefixes) {
        if fact.origin != origin || fact.entry_record {
            path.prefixes.push(fact);
            continue;
        }
        // A point store changes both lanes of a formerly bounded sum.
        if fact.companion.is_some() {
            continue;
        }
        let disjoint = windows::disjoint_range(path, &range, &fact.offset, &fact.count)?;
        if disjoint && !fact.index_bound && !fact.zero_fill {
            path.prefixes.push(fact);
            continue;
        }
        let value = fact
            .field
            .and_then(|offset| values.get(offset))
            .ok_or(OUTSIDE)?;
        let relative = if fact.index_bound {
            index.clone().sub(fact.offset.clone())?
        } else {
            fact.right.clone()
        };
        if compare(
            path.clone(),
            value.clone(),
            relative.clone(),
            fact.comparison,
        )?
        .iter()
        .all(|(_, holds)| *holds)
        {
            if fact.index_bound || fact.zero_fill {
                let relative = index.clone().sub(fact.offset.clone())?;
                if windows::direct_equality(path, &relative, &fact.count)? {
                    fact.count = fact.count.add(Linear::constant(1))?;
                }
            }
            path.prefixes.push(fact);
        } else if disjoint {
            path.prefixes.push(fact);
        } else if indexed_backing
            && !fact.index_bound
            && !fact.zero_fill
            && fact.comparison == Comparison::LessEqual
            && compare(
                path.clone(),
                value.clone(),
                fact.right.clone(),
                Comparison::GreaterEqual,
            )?
            .iter()
            .all(|(_, holds)| *holds)
        {
            // The same interval admits the greater upper bound at every cell.
            fact.right = value.clone();
            path.prefixes.push(fact);
        }
    }
    Ok(())
}

pub(super) fn write(path: &mut Path, range: &windows::WriteWindow) -> Check<()> {
    for mut fact in std::mem::take(&mut path.prefixes) {
        if !fact.mutable
            || fact.origin != range.origin
            || windows::disjoint_range(path, range, &fact.offset, &fact.count)?
        {
            path.prefixes.push(fact);
        } else if !fact.index_bound && windows::direct_equality(path, &range.offset, &fact.offset)?
        {
            let remaining = fact.count.sub(range.count.clone())?;
            if super::known_inequality(&path.facts, &remaining) {
                fact.offset = fact.offset.add(range.count.clone())?;
                fact.count = remaining;
                path.prefixes.push(fact);
            }
        }
    }
    Ok(())
}

pub(super) fn known_zero(
    path: &Path,
    origin: usize,
    start: &Linear,
    count: &Linear,
) -> Check<bool> {
    let zero = Linear::constant(0);
    if super::known_inequality(&path.facts, &count.clone().scale(-1)?) {
        return Ok(true);
    }
    for fact in &path.prefixes {
        if fact.origin == origin
            && fact.field.is_none()
            && fact.comparison == Comparison::Equal
            && windows::direct_equality(path, &fact.right, &zero)?
            && windows::direct_equality(path, &fact.offset, start)?
            && super::known_inequality(&path.facts, &fact.count.clone().sub(count.clone())?)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

// A full-view permutation preserves a universal whose predicate depends
// only on fields of each element. A position-dependent bound can change.
pub(super) fn permutation_invariants(path: &Path, view: &Slice) -> Vec<Prefix> {
    path.prefixes
        .iter()
        .filter(|fact| {
            fact.origin == view.origin
                && fact.field.is_some()
                && !fact.index_bound
                && fact.mutable
                && !fact.entry_record
                && fact.offset == view.offset
                && fact.count == view.length
        })
        .cloned()
        .collect()
}
