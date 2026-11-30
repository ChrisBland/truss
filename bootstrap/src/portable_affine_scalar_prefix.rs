// Copyright Bret Taylor

//! A logical snapshot of an immutable word slice has the same cells as its view.
use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Ty, Value, compare, evaluate_term, prefixes,
    record_goal, retain_true, slot_value,
};
use crate::{
    linear::Linear,
    proof::{
        Predicate, PrefixProjection, PrefixRhs, PrefixSpec, QuantifiedAction, QuantifiedBody,
        QuantifiedClaim, QuantifiedPlace, QuantifiedTerm, Term,
    },
};
use std::collections::BTreeMap;

type Body = QuantifiedBody<Term, QuantifiedPlace>;
type SourceTerm = QuantifiedTerm<Term, QuantifiedPlace>;

fn word_view(path: &Path, entry: &[Value], place: &QuantifiedPlace, ty: Ty) -> bool {
    place.field.is_none()
        && place.element.ty() == ty
        && matches!(ty, Ty::Unsigned(16 | 32 | 64))
        && match slot_value(place.local, path, entry, place.old) {
            Ok(Value::Slice(slice)) => {
                slice.element == ty
                    && (!place.old
                        && !slice.mutable
                        && path.immutable_slices.contains(&slice.origin)
                        || super::scalar_write::tracked(path, slice.origin, ty))
            }
            Ok(Value::Storage(owner)) => {
                !place.old
                    && owner.element == ty
                    && super::scalar_write::tracked(path, owner.origin, ty)
            }
            _ => false,
        }
}

pub(super) fn readonly_word_scope(path: &Path, entry: &[Value]) -> bool {
    let mut view_seen = false;
    entry.iter().all(|value| match value {
        Value::Scalar(_) => true,
        Value::Slice(view)
            if !view.mutable
                && matches!(view.element, Ty::Unsigned(16 | 32 | 64))
                && path.immutable_slices.contains(&view.origin) =>
        {
            view_seen = true;
            true
        }
        _ => false,
    }) && view_seen
}

fn numeric(
    path: &Path,
    entry: &[Value],
    source: &SourceTerm,
    point: Option<&Term>,
) -> Option<Term> {
    let operand = |term| numeric(path, entry, term, point).map(Box::new);
    match source {
        SourceTerm::Free(value) => Some(value.clone()),
        SourceTerm::Bound(0) => point.cloned(),
        SourceTerm::Read {
            sequence,
            index,
            ty,
            projection: None,
        } if word_view(path, entry, sequence, *ty) => {
            let index = operand(index)?;
            if sequence.old {
                Some(Term::EntryIndex {
                    local: sequence.local,
                    storage: None,
                    index,
                    projection: PrefixProjection::Integer(*ty),
                })
            } else {
                Some(Term::Index {
                    local: sequence.local,
                    index,
                    ty: *ty,
                })
            }
        }
        SourceTerm::WordArgument { value, ty } => {
            let SourceTerm::Free(field @ Term::Field { ty: actual, .. }) = value.as_ref() else {
                return None;
            };
            if *actual != *ty || !matches!(ty, Ty::Unsigned(16 | 32 | 64)) {
                return None;
            }
            Some(field.clone())
        }
        SourceTerm::SequenceLength(sequence) => {
            let crate::proof::QuantifiedSequence::View { place, element } = sequence.as_ref()
            else {
                return None;
            };
            if !word_view(path, entry, place, element.ty()) {
                return None;
            }
            let extent = Term::Length(place.local);
            if place.old {
                Some(Term::Old(Box::new(extent)))
            } else {
                Some(extent)
            }
        }
        SourceTerm::Add(a, b) => Some(Term::Add(operand(a)?, operand(b)?)),
        SourceTerm::Subtract(a, b) => Some(Term::Subtract(operand(a)?, operand(b)?)),
        _ => None,
    }
}

fn prefix(
    path: &Path,
    entry: &[Value],
    size: &SourceTerm,
    body: &Body,
    witness: Option<Term>,
) -> Option<PrefixSpec> {
    let Body::Compare(comparison, left, right) = body else {
        return None;
    };
    let SourceTerm::Read {
        sequence,
        index,
        ty,
        projection: None,
    } = left
    else {
        return None;
    };
    if sequence.old || path.word_frame.is_some() || !word_view(path, entry, sequence, *ty) {
        return None;
    }
    let shift = match index.as_ref() {
        SourceTerm::Bound(0) => None,
        SourceTerm::Add(a, b) => {
            let fixed = if matches!(a.as_ref(), SourceTerm::Bound(0)) {
                b
            } else if matches!(b.as_ref(), SourceTerm::Bound(0)) {
                a
            } else {
                return None;
            };
            Some(Box::new(numeric(path, entry, fixed, None)?))
        }
        _ => return None,
    };
    Some(PrefixSpec {
        local: sequence.local,
        storage_offset: None,
        entry: false,
        bound: numeric(path, entry, size, None)?,
        shift,
        projection: PrefixProjection::Integer(*ty),
        comparison: *comparison,
        rhs: PrefixRhs::Fixed(numeric(path, entry, right, None)?),
        lower: None,
        excluded: None,
        mask: None,
        witness,
    })
}

fn predicate(
    path: &Path,
    entry: &[Value],
    formula: &Body,
    point: Option<&Term>,
) -> Option<Predicate> {
    Some(match formula {
        Body::Truth(truth) => Predicate::Truth(*truth),
        Body::Compare(comparison, left, right) => Predicate::Compare(
            *comparison,
            numeric(path, entry, left, point)?,
            numeric(path, entry, right, point)?,
        ),
        Body::And(a, b) => Predicate::And(
            Box::new(predicate(path, entry, a, point)?),
            Box::new(predicate(path, entry, b, point)?),
        ),
        Body::Or(a, b) => Predicate::Or(
            Box::new(predicate(path, entry, a, point)?),
            Box::new(predicate(path, entry, b, point)?),
        ),
        Body::If(condition, yes, no) => Predicate::Conditional {
            condition: Box::new(predicate(path, entry, condition, point)?),
            then_predicate: Box::new(predicate(path, entry, yes, point)?),
            else_predicate: Box::new(predicate(path, entry, no, point)?),
        },
        _ => return None,
    })
}

pub(super) fn has_scalar_coordinates(
    path: &Path,
    entry: &[Value],
    claim: &QuantifiedClaim,
) -> bool {
    predicate(path, entry, &claim.formula, None).is_some()
}

pub(super) fn evaluate(
    claim: &QuantifiedClaim,
    path: &Path,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Option<Conditions>> {
    let direct_read = matches!(
        &claim.formula,
        Body::Compare(_, SourceTerm::Read { .. }, _) | Body::Compare(_, _, SourceTerm::Read { .. })
    );
    if matches!(claim.action, QuantifiedAction::Claim)
        && (direct_read || readonly_word_scope(path, entry) || path.word_frame.is_some())
        && let Some(physical) = predicate(path, entry, &claim.formula, None)
    {
        return super::evaluate_predicate(&physical, path.clone(), entry, false, remaining, roots)
            .map(Some);
    }
    let Body::Quantify {
        existential: false,
        extent,
        body,
    } = &claim.formula
    else {
        return Ok(None);
    };
    let witness = match &claim.action {
        QuantifiedAction::Claim | QuantifiedAction::Generalize { .. } => None,
        QuantifiedAction::Instantiate(points) if points.len() == 1 => Some(points[0].clone()),
        _ => return Ok(None),
    };
    let profile = prefix(path, entry, extent, body, witness);
    if profile.is_none()
        && path.word_frame.is_some()
        && let QuantifiedAction::Generalize { slot, hints } = &claim.action
    {
        let mut sample = path.clone();
        let size = numeric(&sample, entry, extent, None).ok_or(OUTSIDE)?;
        let end = evaluate_term(&size, &mut sample, entry, false, remaining, roots)?;
        record_goal(roots, &sample.facts, end.clone())?;
        record_goal(
            roots,
            &sample.facts,
            Linear::constant(i128::from(u64::MAX) + 1).sub(end.clone())?,
        )?;
        let point = sample.fresh(Ty::Unsigned(64))?;
        if let Some(mut sample) = sample.fact(end.sub(point.clone())?.sub(Linear::constant(1))?)? {
            sample.proof_binders.insert(*slot, point);
            let body = predicate(&sample, entry, body, Some(&Term::Local(*slot))).ok_or(OUTSIDE)?;
            for branch in retain_true(hints, sample, entry, false, true, remaining, roots)? {
                retain_true(&body, branch, entry, false, true, remaining, roots)?;
            }
        }
        let claim = QuantifiedClaim {
            formula: claim.formula.clone(),
            action: QuantifiedAction::Claim,
        };
        let mut current = path.clone();
        if !super::model_facts::holds(&mut current, entry, &claim, false, false, remaining, roots)?
        {
            return Err(OUTSIDE.into());
        }
        return Ok(Some(vec![(current, true)]));
    }
    let Some(spec) = profile else {
        return Ok(None);
    };
    if let QuantifiedAction::Generalize { slot, hints } = &claim.action {
        let mut sample = path.clone();
        let extent = evaluate_term(&spec.bound, &mut sample, entry, false, remaining, roots)?;
        record_goal(roots, &sample.facts, extent.clone())?;
        record_goal(
            roots,
            &sample.facts,
            Linear::constant(i128::from(u64::MAX) + 1).sub(extent.clone())?,
        )?;
        let point = sample.fresh(Ty::Unsigned(64))?;
        if let Some(mut branch) =
            sample.fact(extent.sub(point.clone())?.sub(Linear::constant(1))?)?
        {
            branch.proof_binders.insert(*slot, point);
            let lifted = Term::Local(*slot);
            let Body::Compare(comparison, left, right) = body.as_ref() else {
                return Err(OUTSIDE.into());
            };
            let left = numeric(&branch, entry, left, Some(&lifted)).ok_or(OUTSIDE)?;
            let right = numeric(&branch, entry, right, Some(&lifted)).ok_or(OUTSIDE)?;
            for mut branch in retain_true(hints, branch, entry, false, true, remaining, roots)? {
                let left = evaluate_term(&left, &mut branch, entry, false, remaining, roots)?;
                let right = evaluate_term(&right, &mut branch, entry, false, remaining, roots)?;
                for (branch, truth) in compare(branch, left, right, *comparison)? {
                    if !truth {
                        record_goal(roots, &branch.facts, Linear::constant(-1))?;
                    }
                }
            }
        }
        // The sample and hint-local facts cannot escape the binder.
        return Ok(Some(
            prefixes::evaluate(&spec, path.clone(), entry, false, remaining, roots)?
                .into_iter()
                .filter(|(_, truth)| *truth)
                .collect(),
        ));
    }
    prefixes::evaluate(&spec, path.clone(), entry, false, remaining, roots).map(Some)
}
