// Copyright Bret Taylor

//! Scoped bounded proof over entry and current cells of a typed record owner.

use super::super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Ty, Value, bounds, compare, evaluate_term,
    limit, record_goal, retain_true, slot_value, tick,
};
use crate::{
    linear::Linear,
    proof::{
        Comparison, QuantifiedAction, QuantifiedBody, QuantifiedClaim, QuantifiedPlace,
        QuantifiedSequence, QuantifiedTerm, Term,
    },
};
use std::collections::BTreeMap;

type Body = QuantifiedBody<Term, QuantifiedPlace>;
type TermAt = QuantifiedTerm<Term, QuantifiedPlace>;

struct Frame<'a> {
    entry: &'a [Value],
    roots: &'a mut BTreeMap<Key, Judgment>,
    remaining: &'a mut usize,
}

pub(in super::super) fn empty_domain(
    path: &Path,
    entry: &[Value],
    claim: &QuantifiedClaim,
    old: bool,
) -> Check<Option<bool>> {
    let (
        QuantifiedAction::Claim,
        Body::Quantify {
            existential,
            extent,
            ..
        },
    ) = (&claim.action, &claim.formula)
    else {
        return Ok(None);
    };
    if let TermAt::Free(Term::Field {
        local,
        offset,
        ty: Ty::Unsigned(64),
    }) = extent
    {
        let Ok(field) = slot_value(*local, path, entry, old).and_then(|value| value.field(*offset))
        else {
            return Ok(None);
        };
        let empty = super::super::windows::direct_equality(path, &field, &Linear::constant(0))?;
        return Ok(empty.then_some(!*existential));
    }
    let TermAt::SequenceLength(sequence) = extent else {
        return Ok(None);
    };
    let QuantifiedSequence::View { place, element } = sequence.as_ref() else {
        return Ok(None);
    };
    if place.element != *element {
        return Ok(None);
    }
    let Ok(value) = slot_value(place.local, path, entry, old || place.old) else {
        return Ok(None);
    };
    let length = match value {
        Value::Slice(view) if place.field.is_none() && view.element == element.ty() => view.length,
        value => {
            let Ok(owner) = value.storage_view(place.field) else {
                return Ok(None);
            };
            if owner.element != element.ty() {
                return Ok(None);
            }
            owner.length
        }
    };
    let empty = super::super::windows::direct_equality(path, &length, &Linear::constant(0))?;
    Ok(empty.then_some(!*existential))
}

pub(in super::super) fn check(
    path: &Path,
    entry: &[Value],
    claim: &QuantifiedClaim,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    let [write] = path.record_writes.as_slice() else {
        return Err(OUTSIDE.into());
    };
    if !(path.scoped_owner && path.entry_record_owners.contains_key(&write.origin))
        && !entry
            .iter()
            .any(|owner| matches!(owner, Value::Storage(owner) if owner.origin == write.origin))
    {
        return Err(OUTSIDE.into());
    }
    let mut frame = Frame {
        entry,
        roots,
        remaining,
    };
    let Body::Quantify {
        existential: false,
        extent,
        body,
    } = &claim.formula
    else {
        if !path.proof_binders.is_empty() && matches!(claim.action, QuantifiedAction::Claim) {
            return frame.prove(&claim.formula, path.clone(), None);
        }
        return Err(OUTSIDE.into());
    };
    if !matches!(
        claim.action,
        QuantifiedAction::Claim | QuantifiedAction::Generalize { .. }
    ) {
        return Err(OUTSIDE.into());
    }
    let mut sample = path.clone();
    let count = frame.value(extent, &mut sample, None)?;
    record_goal(frame.roots, &sample.facts, count.clone())?;
    // The binder is a natural. This typed sample covers its complete
    // domain only when the requested interval fits the word index range.
    record_goal(
        frame.roots,
        &sample.facts,
        Linear::constant(i128::from(u64::MAX) + 1).sub(count.clone())?,
    )?;
    let point = sample.fresh(Ty::Unsigned(64))?;
    let Some(within) = sample.fact(count.sub(point.clone())?.sub(Linear::constant(1))?)? else {
        return Ok(());
    };
    for (mut branch, changed) in compare(
        within,
        point.clone(),
        write.index.clone(),
        Comparison::Equal,
    )? {
        // Substitute the checked write point in the equality arm. The
        // old and current memo tables then agree on the index identity.
        let point = if changed { &write.index } else { &point };
        let paths = if let QuantifiedAction::Generalize { slot, hints } = &claim.action {
            branch.proof_binders.insert(*slot, point.clone());
            retain_true(
                hints,
                branch,
                frame.entry,
                false,
                true,
                frame.remaining,
                frame.roots,
            )?
        } else {
            vec![branch]
        };
        for branch in paths {
            frame.prove(body, branch, Some(point))?;
        }
    }
    Ok(())
}

pub(in super::super) fn readonly_witness(
    path: &mut Path,
    entry: &[Value],
    claim: &QuantifiedClaim,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<bool> {
    let (
        QuantifiedAction::Witness(point),
        Body::Quantify {
            existential: true,
            extent,
            body,
        },
    ) = (&claim.action, &claim.formula)
    else {
        return Ok(false);
    };
    if !entry
        .iter()
        .any(|value| matches!(value, Value::BorrowedStorageProduct(_)))
    {
        return Ok(false);
    }
    let point = evaluate_term(point, path, entry, false, remaining, roots)?;
    let mut frame = Frame {
        entry,
        roots,
        remaining,
    };
    let count = frame.value(extent, path, None)?;
    record_goal(frame.roots, &path.facts, point.clone())?;
    record_goal(
        frame.roots,
        &path.facts,
        count.sub(point.clone())?.sub(Linear::constant(1))?,
    )?;
    frame.prove(body, path.clone(), Some(&point))?;
    Ok(true)
}

impl Frame<'_> {
    fn prove(&mut self, formula: &Body, path: Path, point: Option<&Linear>) -> Check<()> {
        for (branch, holds) in self.condition(formula, path, point)? {
            if !holds {
                record_goal(self.roots, &branch.facts, Linear::constant(-1))?;
            }
        }
        Ok(())
    }

    fn value(&mut self, term: &TermAt, path: &mut Path, bound: Option<&Linear>) -> Check<Linear> {
        tick(self.remaining)?;
        match term {
            TermAt::Free(term) => {
                evaluate_term(term, path, self.entry, false, self.remaining, self.roots)
            }
            TermAt::Bound(0) => bound.cloned().ok_or_else(|| OUTSIDE.into()),
            TermAt::Read {
                sequence,
                index,
                ty,
                projection,
            } => self.read(path, sequence, index, *ty, *projection, bound),
            TermAt::SequenceRead {
                sequence,
                index,
                ty,
                projection,
            } => {
                let QuantifiedSequence::View { place, element } = sequence.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                if *element != place.element {
                    return Err(OUTSIDE.into());
                }
                self.read(path, place, index, *ty, *projection, bound)
            }
            TermAt::SequenceLength(sequence) => {
                let QuantifiedSequence::View { place, element } = sequence.as_ref() else {
                    return Err(OUTSIDE.into());
                };
                let owner = slot_value(place.local, path, self.entry, place.old)?.storage()?;
                if place.field.is_some()
                    || *element != place.element
                    || element.ty() != owner.element
                {
                    return Err(OUTSIDE.into());
                }
                Ok(owner.length)
            }
            TermAt::WordArgument { value, ty } => {
                let (minimum, maximum) = bounds(*ty).ok_or(OUTSIDE)?;
                let current = self.value(value, path, bound)?;
                record_goal(
                    self.roots,
                    &path.facts,
                    current.clone().sub(Linear::constant(minimum))?,
                )?;
                record_goal(
                    self.roots,
                    &path.facts,
                    Linear::constant(maximum).sub(current.clone())?,
                )?;
                Ok(current)
            }
            TermAt::Add(left, right) => self
                .value(left, path, bound)?
                .add(self.value(right, path, bound)?),
            TermAt::Subtract(left, right) => self
                .value(left, path, bound)?
                .sub(self.value(right, path, bound)?),
            _ => Err(OUTSIDE.into()),
        }
    }

    fn read(
        &mut self,
        path: &mut Path,
        sequence: &QuantifiedPlace,
        index: &TermAt,
        ty: Ty,
        projection: Option<(Ty, usize)>,
        bound: Option<&Linear>,
    ) -> Check<Linear> {
        let (record, field) = projection.ok_or(OUTSIDE)?;
        let owner = slot_value(sequence.local, path, self.entry, sequence.old)?;
        let view = match owner {
            Value::BorrowedStorageProduct(_) => owner.storage_view(sequence.field)?,
            Value::OwnedStorage { .. } if path.scoped_owner => {
                owner.storage_view(sequence.field)?
            }
            other if sequence.field.is_none() => other.storage()?.view(),
            _ => return Err(OUTSIDE.into()),
        };
        if view.element != record || sequence.element.ty() != record {
            return Err(OUTSIDE.into());
        }
        let index = self.value(index, path, bound)?;
        path.read_record_field(&view, index, field, ty, sequence.old, self.roots)
    }

    fn condition(
        &mut self,
        formula: &Body,
        mut path: Path,
        point: Option<&Linear>,
    ) -> Check<Conditions> {
        tick(self.remaining)?;
        match formula {
            Body::Truth(value) => Ok(vec![(path, *value)]),
            Body::Compare(operator, left, right) => {
                let left = self.value(left, &mut path, point)?;
                let right = self.value(right, &mut path, point)?;
                compare(path, left, right, *operator)
            }
            Body::And(left, right) | Body::Or(left, right) => {
                let continuing = matches!(formula, Body::And(..));
                let mut paths = Vec::new();
                for (path, holds) in self.condition(left, path, point)? {
                    if holds == continuing {
                        paths.extend(self.condition(right, path, point)?);
                    } else {
                        paths.push((path, holds));
                    }
                }
                limit(paths)
            }
            Body::If(guard, yes, no) => {
                let mut paths = Vec::new();
                for (path, holds) in self.condition(guard, path, point)? {
                    paths.extend(self.condition(if holds { yes } else { no }, path, point)?);
                }
                limit(paths)
            }
            Body::Quantify { .. } => Err(OUTSIDE.into()),
        }
    }
}
