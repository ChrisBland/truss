// Copyright Bret Taylor

//! Adjacent comparisons over exact live slice intervals.

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Ty, Value, compare, evaluate_term, lex,
    record_goal,
};
use crate::{
    linear::Linear,
    proof::{Comparison, LexRankSpec, PrefixProjection, PrefixRhs, PrefixSpec},
};
use std::collections::BTreeMap;

#[derive(Clone)]
pub(super) struct Adjacent {
    origin: usize,
    first: Linear,
    end: Linear,
    lexical: Option<LexicalOrder>,
}

#[derive(Clone, PartialEq, Eq)]
struct LexicalOrder {
    record: Ty,
    fields: [usize; 3],
    arena: usize,
    offset: Linear,
    extent: Linear,
}

fn known(facts: &[Linear], goal: &Linear) -> bool {
    super::known_inequality(facts, goal) || super::covers_difference_chain(facts, goal)
}

pub(super) fn forget_writes(path: &mut Path, origin: usize, prefix: Option<&Linear>) {
    path.adjacent.retain(|fact| {
        fact.origin != origin
            || prefix.is_some_and(|prefix| {
                fact.first
                    .clone()
                    .sub(prefix.clone())
                    .is_ok_and(|goal| known(&path.facts, &goal))
            })
    });
}

pub(super) fn lexical_claim(predicate: &crate::proof::Predicate) -> bool {
    matches!(predicate, crate::proof::Predicate::SequencePrefix(spec)
        if matches!(spec.rhs, PrefixRhs::Adjacent)
            && matches!(spec.projection, PrefixProjection::LexRank { .. }))
}

pub(super) fn evaluate(
    spec: &PrefixSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if old
        || spec.entry
        || spec.storage_offset.is_some()
        || spec.lower.is_some()
        || spec.excluded.is_some()
        || spec.mask.is_some()
        || spec.witness.is_some()
        || !matches!(spec.rhs, PrefixRhs::Adjacent)
        || spec.comparison != Comparison::LessEqual
    {
        return Err(OUTSIDE.into());
    }
    let (view, lexical) = match spec.projection {
        PrefixProjection::Integer(Ty::Unsigned(64)) => {
            let view = entry.get(spec.local).ok_or(OUTSIDE)?.clone().slice()?;
            if view.element != Ty::Unsigned(64)
                || !path
                    .paired
                    .as_ref()
                    .is_some_and(|pair| pair.keys() == view.origin)
                || super::record_writes::written_points(&path, view.origin)
                    .next()
                    .is_some()
            {
                return Err(OUTSIDE.into());
            }
            (view, None)
        }
        PrefixProjection::LexRank {
            record,
            fields,
            bytes,
        } => {
            let spec = LexRankSpec {
                keys: spec.local,
                bytes,
                record,
                fields,
            };
            let (view, arena) = lex::input_views(&path, entry, spec, false)?;
            if view.origin >= super::LITERAL_ORIGIN
                || !super::record_writes::native_view(&view)
                    && !path.immutable_slices.contains(&view.origin)
            {
                return Err(OUTSIDE.into());
            }
            let lexical = LexicalOrder {
                record,
                fields,
                arena: arena.origin,
                offset: arena.offset,
                extent: arena.length,
            };
            (view, Some(lexical))
        }
        _ => return Err(OUTSIDE.into()),
    };
    if view.offset != Linear::constant(0) {
        return Err(OUTSIDE.into());
    }
    let count = evaluate_term(&spec.bound, &mut path, entry, false, remaining, roots)?;
    let mut outcomes = Vec::new();
    for (mut path, nonempty) in compare(
        path,
        count.clone(),
        Linear::constant(0),
        Comparison::Greater,
    )? {
        if !nonempty {
            outcomes.push((path, true));
            continue;
        }
        let first = if let Some(shift) = &spec.shift {
            evaluate_term(shift, &mut path, entry, false, remaining, roots)?
        } else {
            Linear::constant(0)
        };
        let end = first.clone().add(count.clone())?;
        record_goal(roots, &path.facts, first.clone())?;
        record_goal(
            roots,
            &path.facts,
            view.length
                .clone()
                .sub(end.clone())?
                .sub(Linear::constant(1))?,
        )?;
        let mut established = false;
        for fact in &path.adjacent {
            if fact.origin == view.origin
                && fact.lexical == lexical
                && known(&path.facts, &first.clone().sub(fact.first.clone())?)
                && known(&path.facts, &fact.end.clone().sub(end.clone())?)
            {
                established = true;
                break;
            }
        }
        if established {
            outcomes.push((path, true));
        } else {
            let mut holds = path.clone();
            holds.adjacent.push(Adjacent {
                origin: view.origin,
                first: first.clone(),
                end: end.clone(),
                lexical: lexical.clone(),
            });
            outcomes.extend([(holds, true), (path, false)]);
        }
    }
    Ok(outcomes)
}
