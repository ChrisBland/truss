// Copyright Bret Taylor

//! A checked prefix rules out every match except the newest suffix.

use std::collections::BTreeMap;

use super::{Check, Judgment, Key, OUTSIDE, Path, Value, evaluate_term, record_goal, windows};
use crate::{
    linear::Linear,
    proof::{BytePatternSpec, ByteWindow},
};

const LIMIT: usize = 16;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Fact {
    first: Span,
    last: Option<Span>,
    pattern: Vec<u8>,
}

#[derive(Clone, PartialEq, Eq)]
struct Span {
    origin: usize,
    start: Linear,
    count: Linear,
}

impl Fact {
    fn spans(&self) -> impl Iterator<Item = &Span> {
        std::iter::once(&self.first).chain(&self.last)
    }

    pub(super) fn preserved_after_call(
        &self,
        path: &Path,
        writes_before: Option<usize>,
    ) -> Check<bool> {
        for span in self.spans() {
            if !windows::preserved_after_call(
                path,
                writes_before,
                span.origin,
                &span.start,
                &span.count,
            )? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn count(&self) -> Check<Linear> {
        let count = self.first.count.clone();
        match &self.last {
            Some(last) => count.add(last.count.clone()),
            None => Ok(count),
        }
    }

    fn observed_from_end<'a>(&self, path: &'a Path, distance: i128) -> Check<Option<&'a Linear>> {
        let distance = Linear::constant(distance);
        let (span, offset) = if let Some(last) = &self.last {
            let relative = last.count.clone().sub(distance.clone())?;
            if covers(path, &relative) {
                (last, relative)
            } else if covers(path, &relative.clone().scale(-1)?.sub(Linear::constant(1))?) {
                (&self.first, self.first.count.clone().add(relative)?)
            } else {
                return Ok(None);
            }
        } else {
            (&self.first, self.first.count.clone().sub(distance)?)
        };
        let index = span.start.clone().add(offset)?;
        Ok(path.reads.get(&(span.origin, index)))
    }
}

pub(super) fn retain(
    spec: &BytePatternSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    require: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Path> {
    if spec.witness.is_some() || spec.pattern.is_empty() || spec.pattern.len() > 8 {
        return Err(OUTSIDE.into());
    }
    let first = span(&spec.view.first, &mut path, entry, old, remaining, roots)?;
    let last = spec
        .view
        .last
        .as_ref()
        .map(|last| span(last, &mut path, entry, old, remaining, roots))
        .transpose()?;
    let target = Fact {
        first,
        last,
        pattern: spec.pattern.clone(),
    };
    if path.byte_patterns.contains(&target) {
        return Ok(path);
    }
    if require {
        let count = target.count()?;
        let width = Linear::constant(target.pattern.len() as i128);
        if !known_absent(&path, &target, &count, &width)? {
            // The short branch cannot contain this pattern. Keep the size
            // assumption local to the test of the one newest candidate.
            let enough = count.clone().sub(width.clone())?;
            if let Some(eligible) = path.clone().fact(enough)? {
                let previous = count.sub(Linear::constant(1))?;
                if !known_absent(&eligible, &target, &previous, &width)?
                    || !mismatching_suffix(&eligible, &target)?
                {
                    record_goal(roots, &eligible.facts, Linear::constant(-1))?;
                }
            }
        }
    }
    keep(&mut path, target)?;
    Ok(path)
}

pub(super) fn keep(path: &mut Path, fact: Fact) -> Check<()> {
    if path.byte_patterns.len() >= LIMIT {
        return Err("portable byte pattern fact budget exhausted".into());
    }
    path.byte_patterns.push(fact);
    Ok(())
}

fn span(
    window: &ByteWindow,
    path: &mut Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Span> {
    if window.sequence.file_image
        || !matches!(
            super::slot_value(
                window.sequence.local,
                path,
                entry,
                old || window.sequence.old
            )?,
            Value::Slice(_)
        )
    {
        return Err(OUTSIDE.into());
    }
    let (view, snapshot) = windows::view(window.sequence, path, entry, old)?;
    if snapshot {
        return Err(OUTSIDE.into());
    }
    let start = evaluate_term(&window.start, path, entry, old, remaining, roots)?;
    let count = evaluate_term(&window.length, path, entry, old, remaining, roots)?;
    let room = view.length.sub(start.clone())?.sub(count.clone())?;
    for guard in [&start, &count, &room] {
        record_goal(roots, &path.facts, guard.clone())?;
    }
    Ok(Span {
        origin: view.origin,
        start: view.offset.add(start)?,
        count,
    })
}

pub(super) fn covers(path: &Path, goal: &Linear) -> bool {
    goal.terms.is_empty() && goal.constant >= 0
        || path
            .facts
            .iter()
            .any(|fact| fact.terms == goal.terms && fact.constant <= goal.constant)
}

// A checked exact equality can reduce a bound about a freshly returned
// count to the bound already known on an input extent.
pub(super) fn window_bound(path: &Path, goal: &Linear) -> Check<bool> {
    if covers(path, goal) {
        return Ok(true);
    }
    if !path.has_written {
        return Ok(false);
    }
    for relation in &path.facts {
        if relation.terms.len() > 1
            && path.facts.contains(&relation.clone().scale(-1)?)
            && covers(path, &goal.clone().add(relation.clone())?)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn known_absent(path: &Path, target: &Fact, count: &Linear, width: &Linear) -> Check<bool> {
    let short = width.clone().sub(count.clone())?.sub(Linear::constant(1))?;
    if covers(path, &short) {
        return Ok(true);
    }
    for prior in &path.byte_patterns {
        if prior.pattern != target.pattern
            || !window_bound(path, &prior.count()?.sub(count.clone())?)?
        {
            continue;
        }
        if same_prefix(path, prior, target, count.clone())? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn same_prefix(path: &Path, left: &Fact, right: &Fact, mut count: Linear) -> Check<bool> {
    let mut left = left.spans().cloned();
    let mut right = right.spans().cloned();
    let mut before = left.next();
    let mut after = right.next();
    let zero = Linear::constant(0);
    while let (Some(a), Some(b)) = (&mut before, &mut after) {
        if windows::direct_equality(path, &count, &zero)? {
            return Ok(true);
        }
        let room_a = a.count.clone().sub(count.clone())?;
        let room_b = b.count.clone().sub(count.clone())?;
        let end = window_bound(path, &room_a)? && window_bound(path, &room_b)?;
        let shorter = b.count.clone().sub(a.count.clone())?;
        let (take, first) = if end {
            (count.clone(), true)
        } else if window_bound(path, &shorter)? {
            (a.count.clone(), true)
        } else if window_bound(path, &shorter.scale(-1)?)? {
            (b.count.clone(), false)
        } else {
            return Ok(false);
        };
        if !windows::pattern_ranges_equal(path, (a.origin, &a.start), (b.origin, &b.start), &take)?
        {
            return Ok(false);
        }
        if end {
            return Ok(true);
        }
        count = count.sub(take.clone())?;
        if first {
            b.start = b.start.clone().add(take.clone())?;
            b.count = b.count.clone().sub(take)?;
            before = left.next();
        } else {
            a.start = a.start.clone().add(take.clone())?;
            a.count = a.count.clone().sub(take)?;
            after = right.next();
        }
    }
    windows::direct_equality(path, &count, &zero)
}

fn mismatching_suffix(path: &Path, target: &Fact) -> Check<bool> {
    for (index, &byte) in target.pattern.iter().rev().enumerate() {
        let Some(observed) = target.observed_from_end(path, index as i128 + 1)? else {
            continue;
        };
        let delta = observed.clone().sub(Linear::constant(i128::from(byte)))?;
        if super::byte_literal_equality(&delta)
            .is_some_and(|atom| path.byte_exclusions.contains(&atom))
        {
            return Ok(true);
        }
        for half in [delta.clone(), delta.scale(-1)?] {
            if covers(path, &half.sub(Linear::constant(1))?) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

pub(super) fn forget(path: &mut Path, origin: usize) {
    path.byte_patterns
        .retain(|fact| fact.spans().all(|span| span.origin != origin));
}

pub(super) fn forget_range(path: &mut Path, write: &windows::WriteWindow) -> Check<()> {
    for fact in std::mem::take(&mut path.byte_patterns) {
        let mut keep = true;
        for span in fact.spans() {
            keep &= span.origin != write.origin
                || windows::disjoint_range(path, write, &span.start, &span.count)?;
        }
        if keep {
            path.byte_patterns.push(fact);
        }
    }
    Ok(())
}
