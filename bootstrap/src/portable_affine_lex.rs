// Copyright Bret Taylor

//! Lexical order on typed descriptors into one immutable byte arena.

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Slice, Ty, Value, compare, evaluate_term,
    record_goal, slot_value, windows,
};
use crate::{
    linear::Linear,
    proof::{Comparison, LexRankSpec, LexWitnessSpec, Term},
};
use std::collections::BTreeMap;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct RankKey {
    origin: usize,
    offset: Linear,
    extent: Linear,
    descriptor: [Linear; 3],
}

pub(super) fn input_views(
    path: &Path,
    entry: &[Value],
    spec: LexRankSpec,
    old: bool,
) -> Check<(Slice, Slice)> {
    let keys = slot_value(spec.keys, path, entry, old)?.slice()?;
    let arena = slot_value(spec.bytes, path, entry, old)?.slice()?;
    if keys.element != spec.record
        || arena.element != Ty::Unsigned(8)
        || arena.mutable
        || !path.immutable_slices.contains(&arena.origin)
        || spec.fields.iter().any(|&field| {
            keys.record_fields
                .as_ref()
                .and_then(|layout| layout.field(field))
                .is_none_or(|field| field.ty != Ty::Unsigned(64))
        })
    {
        return Err(OUTSIDE.into());
    }
    Ok((keys, arena))
}

fn descriptor(
    path: &mut Path,
    keys: &Slice,
    point: Linear,
    fields: [usize; 3],
    old: bool,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<[Linear; 3]> {
    let [offset, length, index] = fields;
    Ok([
        path.read_record_field(keys, point.clone(), offset, Ty::Unsigned(64), old, roots)?,
        path.read_record_field(keys, point.clone(), length, Ty::Unsigned(64), old, roots)?,
        path.read_record_field(keys, point, index, Ty::Unsigned(64), old, roots)?,
    ])
}

fn rank(path: &mut Path, arena: &Slice, descriptor: [Linear; 3]) -> Check<Linear> {
    let key = RankKey {
        origin: arena.origin,
        offset: arena.offset.clone(),
        extent: arena.length.clone(),
        descriptor,
    };
    if let Some(previous) = path.lex_ranks.get(&key) {
        return Ok(previous.clone());
    }
    // Proof-only order does not assign a machine width to a spelling.
    let fresh = path.fresh_symbol()?;
    path.lex_ranks.insert(key, fresh.clone());
    Ok(fresh)
}

pub(super) fn rank_at(
    path: &mut Path,
    keys: &Slice,
    point: Linear,
    arena: &Slice,
    fields: [usize; 3],
    old: bool,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Linear> {
    let key = descriptor(path, keys, point, fields, old, roots)?;
    rank(path, arena, key)
}

pub(super) fn observe(
    spec: LexRankSpec,
    index: &Term,
    path: &mut Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Linear> {
    let (keys, arena) = input_views(path, entry, spec, old)?;
    let point = evaluate_term(index, path, entry, old, remaining, roots)?;
    rank_at(path, &keys, point, &arena, spec.fields, old, roots)
}

fn order(
    path: Path,
    left_rank: &Linear,
    right_rank: &Linear,
    left: &Linear,
    right: &Linear,
    tie: Option<(&Linear, &Linear)>,
) -> Check<Conditions> {
    let mut outcomes = Vec::new();
    for kind in [Comparison::Less, Comparison::Greater, Comparison::Equal] {
        for (path, holds) in compare(path.clone(), left.clone(), right.clone(), kind)? {
            if !holds {
                continue;
            }
            if kind == Comparison::Equal
                && let Some((a, b)) = tie
            {
                outcomes.extend(order(path, left_rank, right_rank, a, b, None)?);
            } else {
                outcomes.extend(
                    compare(path, left_rank.clone(), right_rank.clone(), kind)?
                        .into_iter()
                        .filter(|(_, holds)| *holds),
                );
            }
        }
    }
    Ok(outcomes)
}

pub(super) fn witness(
    spec: &LexWitnessSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if old {
        return Err(OUTSIDE.into());
    }
    let (keys, arena) = input_views(&path, entry, spec.view, false)?;
    let left = evaluate_term(&spec.left, &mut path, entry, false, remaining, roots)?;
    let a = descriptor(&mut path, &keys, left, spec.view.fields, false, roots)?;
    let right = evaluate_term(&spec.right, &mut path, entry, false, remaining, roots)?;
    let b = descriptor(&mut path, &keys, right, spec.view.fields, false, roots)?;
    let matched = evaluate_term(&spec.matched, &mut path, entry, false, remaining, roots)?;
    let left_more = a[1].clone().sub(matched.clone())?;
    let right_more = b[1].clone().sub(matched.clone())?;
    for goal in [
        matched.clone(),
        left_more.clone(),
        right_more.clone(),
        arena.length.clone().sub(a[0].clone())?.sub(a[1].clone())?,
        arena.length.clone().sub(b[0].clone())?.sub(b[1].clone())?,
    ] {
        record_goal(roots, &path.facts, goal)?;
    }
    let first = arena.offset.clone().add(a[0].clone())?;
    let second = arena.offset.clone().add(b[0].clone())?;
    if !windows::known_window(
        &path,
        (arena.origin, false, &first),
        (arena.origin, false, &second),
        &matched,
    )? {
        return Err("lexical witness has no matching byte prefix".into());
    }
    let left_rank = rank(&mut path, &arena, a.clone())?;
    let right_rank = rank(&mut path, &arena, b.clone())?;
    let zero = Linear::constant(0);
    let mut outcomes = Vec::new();
    for (state, left_continues) in compare(path, left_more, zero.clone(), Comparison::Greater)? {
        if !left_continues {
            outcomes.extend(order(
                state,
                &left_rank,
                &right_rank,
                &a[1],
                &b[1],
                Some((&a[2], &b[2])),
            )?);
            continue;
        }
        for (mut state, right_continues) in
            compare(state, right_more.clone(), zero.clone(), Comparison::Greater)?
        {
            if !right_continues {
                outcomes.extend(order(
                    state,
                    &left_rank,
                    &right_rank,
                    &a[1],
                    &b[1],
                    Some((&a[2], &b[2])),
                )?);
                continue;
            }
            let left_byte = state.read(
                arena.clone(),
                a[0].clone().add(matched.clone())?,
                Ty::Unsigned(8),
                false,
                roots,
            )?;
            let right_byte = state.read(
                arena.clone(),
                b[0].clone().add(matched.clone())?,
                Ty::Unsigned(8),
                false,
                roots,
            )?;
            for (state, different) in compare(
                state,
                left_byte.clone(),
                right_byte.clone(),
                Comparison::NotEqual,
            )? {
                if different {
                    outcomes.extend(order(
                        state,
                        &left_rank,
                        &right_rank,
                        &left_byte,
                        &right_byte,
                        None,
                    )?);
                } else {
                    record_goal(roots, &state.facts, Linear::constant(-1))?;
                }
            }
        }
    }
    Ok(outcomes)
}

#[derive(Clone, PartialEq, Eq)]
struct BoundView {
    origin: usize,
    offset: Linear,
    extent: Linear,
    arena: usize,
    arena_offset: Linear,
    arena_extent: Linear,
    fields: [usize; 3],
}

#[derive(Clone)]
pub(super) struct Bound {
    view: BoundView,
    count: Linear,
    upper: Linear,
}

pub(super) fn bound_claim(predicate: &crate::proof::Predicate) -> bool {
    use crate::proof::{Predicate, PrefixProjection, PrefixRhs};
    matches!(predicate, Predicate::SequencePrefix(spec)
        if matches!(spec.projection, PrefixProjection::LexRank { .. })
            && matches!(spec.rhs, PrefixRhs::Fixed(_)) && spec.witness.is_none())
}

pub(super) fn forget_bounds(path: &mut Path, origin: usize) {
    path.lex_bounds.retain(|bound| bound.view.origin != origin);
}

pub(super) fn bounded(
    claim: &crate::proof::PrefixSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    use crate::proof::{PrefixProjection, PrefixRhs};
    let PrefixProjection::LexRank {
        record,
        fields,
        bytes,
    } = claim.projection
    else {
        return Err(OUTSIDE.into());
    };
    let PrefixRhs::Fixed(threshold) = &claim.rhs else {
        return Err(OUTSIDE.into());
    };
    if old
        || claim.entry
        || claim.storage_offset.is_some()
        || claim.shift.is_some()
        || claim.mask.is_some()
        || claim.lower.is_some()
        || claim.excluded.is_some()
        || claim.comparison != Comparison::LessEqual
        || !matches!(threshold, Term::LexRank { view, .. } if view.bytes == bytes && view.fields == fields && view.record == record)
    {
        return Err(OUTSIDE.into());
    }
    let (keys, arena) = input_views(
        &path,
        entry,
        LexRankSpec {
            keys: claim.local,
            bytes,
            record,
            fields,
        },
        false,
    )?;
    let view = BoundView {
        origin: keys.origin,
        offset: keys.offset.clone(),
        extent: keys.length.clone(),
        arena: arena.origin,
        arena_offset: arena.offset.clone(),
        arena_extent: arena.length.clone(),
        fields,
    };
    let count = evaluate_term(&claim.bound, &mut path, entry, false, remaining, roots)?;
    let domains = if claim.witness.is_some() {
        vec![(path, true)]
    } else if super::known_inequality(&path.facts, &count.clone().scale(-1)?) {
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
    let mut results = Vec::new();
    for (mut path, populated) in domains {
        if !populated {
            results.push((path, claim.witness.is_none()));
            continue;
        }
        record_goal(roots, &path.facts, keys.length.clone().sub(count.clone())?)?;
        let upper = evaluate_term(threshold, &mut path, entry, false, remaining, roots)?;
        let known = path.lex_bounds.iter().any(|previous| {
            previous.view == view && previous.count == count && previous.upper == upper
        });
        if let Some(point) = &claim.witness {
            if !known {
                return Err(OUTSIDE.into());
            }
            let point = evaluate_term(point, &mut path, entry, false, remaining, roots)?;
            record_goal(roots, &path.facts, point.clone())?;
            record_goal(
                roots,
                &path.facts,
                count.clone().sub(point.clone())?.sub(Linear::constant(1))?,
            )?;
            let rank = rank_at(&mut path, &keys, point, &arena, fields, false, roots)?;
            results.extend(
                compare(path, rank, upper, Comparison::LessEqual)?
                    .into_iter()
                    .filter(|(_, holds)| *holds),
            );
        } else if known {
            results.push((path, true));
        } else {
            if path.lex_bounds.len() >= 16 {
                return Err(OUTSIDE.into());
            }
            let mut assumed = path.clone();
            assumed.lex_bounds.push(Bound {
                view: view.clone(),
                count: count.clone(),
                upper,
            });
            results.extend([(assumed, true), (path, false)]);
        }
    }
    Ok(results)
}
