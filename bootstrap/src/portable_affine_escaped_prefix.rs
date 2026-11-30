// Copyright Bret Taylor

//! Whole escaped ranges over immutable byte views. A range can be copied
//! as a fact or joined to an adjacent range with the same exact alphabet.

use super::{
    Check, Conditions, Judgment, Key, LITERAL_ORIGIN, OUTSIDE, Path, Value, evaluate_term,
    record_goal, slot_value, windows,
};
use crate::{ir::Ty, linear::Linear, proof::EscapedPrefixSpec};
use std::collections::BTreeMap;

const LIMIT: usize = 16;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct EscapedPrefix {
    origin: usize,
    start: Linear,
    end: Linear,
    delimiter: u8,
    escape: u8,
}

impl EscapedPrefix {
    fn same_alphabet(&self, other: &Self) -> bool {
        self.origin == other.origin
            && self.delimiter == other.delimiter
            && self.escape == other.escape
    }
}

pub(super) fn evaluate(
    spec: &EscapedPrefixSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if spec.local >= entry.len() {
        return Err(OUTSIDE.into());
    }
    let view = slot_value(spec.local, &path, entry, old)?.slice()?;
    if view.mutable
        || view.origin >= LITERAL_ORIGIN
        || view.element != Ty::Unsigned(8)
        || spec.delimiter == spec.escape
    {
        return Err(OUTSIDE.into());
    }
    let start = evaluate_term(&spec.start, &mut path, entry, old, remaining, roots)?;
    let end = evaluate_term(&spec.end, &mut path, entry, old, remaining, roots)?;
    let count = end.clone().sub(start.clone())?;
    for bound in [start.clone(), count.clone(), view.length.sub(end.clone())?] {
        record_goal(roots, &path.facts, bound)?;
    }
    let target = EscapedPrefix {
        origin: view.origin,
        start: view.offset.clone().add(start)?,
        end: view.offset.add(end)?,
        delimiter: spec.delimiter,
        escape: spec.escape,
    };
    if windows::direct_equality(&path, &target.start, &target.end)? {
        return Ok(vec![(path, true)]);
    }
    if path.escaped_prefixes.contains(&target) {
        return Ok(vec![(path, true)]);
    }
    let established = joined(&path, &target)? || observed(&path, &target, &count)?;
    if path.escaped_prefixes.len() == LIMIT {
        return Err("escaped prefix fact budget exhausted".into());
    }
    if established {
        path.escaped_prefixes.push(target);
        return Ok(vec![(path, true)]);
    }
    let mut assumed = path.clone();
    assumed.escaped_prefixes.push(target);
    Ok(vec![(assumed, true), (path, false)])
}

fn joined(path: &Path, target: &EscapedPrefix) -> Check<bool> {
    for left in &path.escaped_prefixes {
        if !left.same_alphabet(target)
            || !windows::direct_equality(path, &left.start, &target.start)?
        {
            continue;
        }
        if windows::direct_equality(path, &left.end, &target.end)? {
            return Ok(true);
        }
        for right in &path.escaped_prefixes {
            if right.same_alphabet(target)
                && windows::direct_equality(path, &left.end, &right.start)?
                && windows::direct_equality(path, &right.end, &target.end)?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn observed(path: &Path, target: &EscapedPrefix, count: &Linear) -> Check<bool> {
    let Some(first) = path.reads.get(&(target.origin, target.start.clone())) else {
        return Ok(false);
    };
    let escape = Linear::constant(i128::from(target.escape));
    if windows::direct_equality(path, count, &Linear::constant(2))?
        && windows::direct_equality(path, first, &escape)?
    {
        return Ok(true);
    }
    let delimiter = Linear::constant(i128::from(target.delimiter));
    for index in 0..path.reads.len() as i128 {
        let at = target.start.clone().add(Linear::constant(index))?;
        let Some(value) = path.reads.get(&(target.origin, at)) else {
            return Ok(false);
        };
        if !different(path, value, &delimiter)? || !different(path, value, &escape)? {
            return Ok(false);
        }
        if windows::direct_equality(path, count, &Linear::constant(index + 1))? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn different(path: &Path, left: &Linear, right: &Linear) -> Check<bool> {
    let difference = left.clone().sub(right.clone())?;
    for half in [difference.clone(), difference.scale(-1)?] {
        let strict = half.sub(Linear::constant(1))?;
        if strict.terms.is_empty() && strict.constant >= 0
            || path
                .facts
                .iter()
                .any(|fact| fact.terms == strict.terms && fact.constant <= strict.constant)
        {
            return Ok(true);
        }
    }
    Ok(false)
}
