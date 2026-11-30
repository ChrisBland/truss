// Copyright Bret Taylor

//! Typed heap-edge universals transported across a bounded set of point writes.

use super::{
    Check, Judgment, Key, OUTSIDE, Path, Slice, Ty, Value, compare, evaluate_term, lex,
    record_goal, record_writes,
};
use crate::{
    linear::Linear,
    proof::{Comparison, LexRankSpec, PrefixProjection, PrefixRhs, PrefixSpec},
};
use std::collections::BTreeMap;

#[derive(Clone)]
pub(super) struct HeapEdge {
    pub(super) origin: usize,
    extent: Linear,
    lower: Linear,
    excluded: Option<Linear>,
    child: i128,
    lexical: Option<LexicalOrder>,
}

#[derive(Clone)]
struct LexicalOrder {
    arena: Slice,
    fields: [usize; 3],
}

impl HeapEdge {
    fn same_order(&self, other: &Self) -> bool {
        match (&self.lexical, &other.lexical) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                a.fields == b.fields
                    && a.arena.origin == b.arena.origin
                    && a.arena.offset == b.arena.offset
                    && a.arena.length == b.arena.length
            }
            _ => false,
        }
    }

    fn child_index(&self, parent: &Linear) -> Check<Linear> {
        parent.clone().scale(2)?.add(Linear::constant(self.child))
    }

    fn guards(&self, point: &Linear) -> Check<[Linear; 3]> {
        Ok([
            point.clone(),
            self.extent
                .clone()
                .sub(point.clone())?
                .sub(Linear::constant(1))?,
            point.clone().sub(self.lower.clone())?,
        ])
    }

    fn require(
        &self,
        path: &Path,
        point: &Linear,
        roots: &mut BTreeMap<Key, Judgment>,
    ) -> Check<()> {
        for row in self.guards(point)? {
            record_goal(roots, &path.facts, row)?;
        }
        if let Some(excluded) = &self.excluded {
            for (branch, equal) in compare(
                path.clone(),
                point.clone(),
                excluded.clone(),
                Comparison::Equal,
            )? {
                if equal {
                    record_goal(roots, &branch.facts, Linear::constant(-1))?;
                }
            }
        }
        Ok(())
    }

    fn samples(&self, mut sample: Path) -> Check<Vec<(Path, Linear)>> {
        let point = sample.fresh(Ty::Unsigned(64))?;
        for guard in self.guards(&point)? {
            let Some(known) = sample.fact(guard)? else {
                return Ok(Vec::new());
            };
            sample = known;
        }
        let Some(excluded) = &self.excluded else {
            return Ok(vec![(sample, point)]);
        };
        Ok(compare(
            sample,
            point.clone(),
            excluded.clone(),
            Comparison::NotEqual,
        )?
        .into_iter()
        .filter_map(|(path, admitted)| admitted.then(|| (path, point.clone())))
        .collect())
    }
}

enum Inverse {
    Point(Linear),
    Impossible,
    NeedsRefutation,
}

fn possible_parent(site: &Linear, bias: i128) -> Check<Inverse> {
    let translated = site.clone().sub(Linear::constant(bias))?;
    if translated
        .terms
        .values()
        .any(|coefficient| coefficient % 2 != 0)
    {
        return Ok(Inverse::NeedsRefutation);
    }
    if translated.constant % 2 != 0 {
        return Ok(Inverse::Impossible);
    }
    Ok(Inverse::Point(Linear {
        constant: translated.constant / 2,
        terms: translated
            .terms
            .into_iter()
            .map(|(symbol, coefficient)| (symbol, coefficient / 2))
            .collect(),
    }))
}

fn candidate_paths(goal: &HeapEdge, mut path: Path, point: &Linear) -> Check<Vec<Path>> {
    for guard in goal.guards(point)? {
        let Some(admitted) = path.fact(guard)? else {
            return Ok(Vec::new());
        };
        path = admitted;
    }
    let Some(excluded) = &goal.excluded else {
        return Ok(vec![path]);
    };
    Ok(
        compare(path, point.clone(), excluded.clone(), Comparison::NotEqual)?
            .into_iter()
            .filter_map(|(path, admitted)| admitted.then_some(path))
            .collect(),
    )
}

fn values_at(
    edge: &HeapEdge,
    path: &mut Path,
    source: &Slice,
    point: &Linear,
    child: &Linear,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<(Linear, Linear)> {
    let read = |path: &mut Path, point: &Linear, roots: &mut BTreeMap<Key, Judgment>| {
        if let Some(order) = &edge.lexical {
            lex::rank_at(
                path,
                source,
                point.clone(),
                &order.arena,
                order.fields,
                false,
                roots,
            )
        } else if path
            .paired
            .as_ref()
            .is_some_and(|pair| pair.keys() == source.origin)
        {
            super::pairs::read(path, source, point.clone(), false, roots)
        } else {
            path.read(
                source.clone(),
                point.clone(),
                Ty::Unsigned(64),
                false,
                roots,
            )
        }
    };
    let parent = read(path, point, roots)?;
    let child = read(path, child, roots)?;
    Ok((parent, child))
}

fn verify_current(
    goal: &HeapEdge,
    path: Path,
    source: &Slice,
    point: &Linear,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    let child = goal.child_index(point)?;
    for mut branch in candidate_paths(goal, path, point)? {
        let (parent, child) = values_at(goal, &mut branch, source, point, &child, roots)?;
        record_goal(roots, &branch.facts, parent.sub(child)?)?;
    }
    Ok(())
}

pub(super) fn retain(
    spec: &PrefixSpec,
    mut path: Path,
    entry: &[Value],
    require: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Vec<Path>> {
    let PrefixRhs::HeapChild(child @ (1 | 2)) = spec.rhs else {
        return Err(OUTSIDE.into());
    };
    let source = entry.get(spec.local).ok_or(OUTSIDE)?.clone().slice()?;
    if spec.storage_offset.is_some()
        || spec.entry
        || spec.shift.is_some()
        || spec.mask.is_some()
        || spec.comparison != Comparison::GreaterEqual
        || source.offset != Linear::constant(0)
    {
        return Err(OUTSIDE.into());
    }
    let lexical = match spec.projection {
        PrefixProjection::Integer(Ty::Unsigned(64))
            if source.element == Ty::Unsigned(64)
                && (!source.mutable
                    || path
                        .paired
                        .as_ref()
                        .is_some_and(|pair| pair.keys() == source.origin)) =>
        {
            None
        }
        PrefixProjection::LexRank {
            record,
            fields,
            bytes,
        } => {
            let (_, arena) = lex::input_views(
                &path,
                entry,
                LexRankSpec {
                    keys: spec.local,
                    record,
                    fields,
                    bytes,
                },
                false,
            )?;
            if source.mutable && !record_writes::native_view(&source) {
                return Err(OUTSIDE.into());
            }
            Some(LexicalOrder { arena, fields })
        }
        _ => return Err(OUTSIDE.into()),
    };
    let extent = evaluate_term(&spec.bound, &mut path, entry, false, remaining, roots)?;
    // The fresh candidate has the word index domain. Every natural
    // in the quantified range must fit that domain.
    record_goal(
        roots,
        &path.facts,
        Linear::constant(i128::from(u64::MAX) + 1).sub(extent.clone())?,
    )?;
    let lower = spec
        .lower
        .as_ref()
        .map(|x| evaluate_term(x, &mut path, entry, false, remaining, roots))
        .transpose()?
        .unwrap_or(Linear::constant(0));
    let excluded = spec
        .excluded
        .as_ref()
        .map(|x| evaluate_term(x, &mut path, entry, false, remaining, roots))
        .transpose()?;
    let goal = HeapEdge {
        origin: source.origin,
        extent,
        lower,
        excluded,
        child: i128::from(child),
        lexical,
    };
    let epoch = if goal.lexical.is_some() {
        path.record_generation
    } else {
        0
    };
    let writes: Vec<_> = record_writes::written_points_at(&path, source.origin, epoch)
        .cloned()
        .collect();
    if !require {
        if spec.witness.is_some() || !writes.is_empty() {
            return Err(OUTSIDE.into());
        }
        for (sample, point) in goal.samples(path.clone())? {
            sample.check_index(&source, &point, roots)?;
            sample.check_index(&source, &goal.child_index(&point)?, roots)?;
        }
        path.heap_edges.push(goal);
        return Ok(vec![path]);
    }
    let Some(previous) = path
        .heap_edges
        .iter()
        .rev()
        .find(|prior| {
            prior.origin == goal.origin && prior.child == goal.child && prior.same_order(&goal)
        })
        .cloned()
    else {
        if spec.witness.is_some() {
            return Err(OUTSIDE.into());
        }
        // Without an entry universal, a window may still contain at most
        // its lower endpoint. Prove that bound and verify the endpoint.
        let maximum = goal.lower.clone().add(Linear::constant(1))?;
        record_goal(roots, &path.facts, maximum.sub(goal.extent.clone())?)?;
        verify_current(&goal, path.clone(), &source, &goal.lower, roots)?;
        return Ok(vec![path]);
    };
    if let Some(witness) = &spec.witness {
        if !writes.is_empty() {
            return Err(OUTSIDE.into());
        }
        let point = evaluate_term(witness, &mut path, entry, false, remaining, roots)?;
        goal.require(&path, &point, roots)?;
        previous.require(&path, &point, roots)?;
        let (parent, child) = values_at(
            &goal,
            &mut path,
            &source,
            &point,
            &goal.child_index(&point)?,
            roots,
        )?;
        return Ok(compare(path, parent, child, Comparison::GreaterEqual)?
            .into_iter()
            .filter_map(|(path, admitted)| admitted.then_some(path))
            .collect());
    }

    // Any parent outside this finite set sees exactly the entry heap edge.
    // Check either one-element extension and any formerly excluded point.
    let extension = goal.extent.clone().sub(previous.extent.clone())?;
    let mut candidates = writes.clone();
    if extension == Linear::constant(1) {
        if !candidates.contains(&previous.extent) {
            candidates.push(previous.extent.clone());
        }
    } else {
        record_goal(roots, &path.facts, extension.scale(-1)?)?;
    }
    let earlier = previous.lower.clone().sub(goal.lower.clone())?;
    if earlier == Linear::constant(1) {
        if !candidates.contains(&goal.lower) {
            candidates.push(goal.lower.clone());
        }
    } else {
        record_goal(roots, &path.facts, earlier.scale(-1)?)?;
    }
    // The entry universal has no fact at its one excluded parent.
    if let Some(omitted) = previous.excluded
        && !candidates.contains(&omitted)
    {
        candidates.push(omitted);
    }
    for site in &writes {
        match possible_parent(site, goal.child)? {
            Inverse::Point(parent) if !candidates.contains(&parent) => candidates.push(parent),
            Inverse::Point(_) | Inverse::Impossible => {}
            Inverse::NeedsRefutation => {
                for (sample, point) in goal.samples(path.clone())? {
                    let child = goal.child_index(&point)?;
                    for (outcome, equal) in compare(sample, child, site.clone(), Comparison::Equal)?
                    {
                        if equal {
                            record_goal(roots, &outcome.facts, Linear::constant(-1))?;
                        }
                    }
                }
            }
        }
    }
    for point in candidates {
        verify_current(&goal, path.clone(), &source, &point, roots)?;
    }
    Ok(vec![path])
}
