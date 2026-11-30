// Copyright Bret Taylor

//! Apply a checked one-cell update theorem without evaluating its body.

use super::super::{
    Check, Judgment, Key, OUTSIDE, Path, Value, Values, evaluate_term, limit, retain_true, tick,
};
use super::{owner_element, owner_fields, store};
use crate::{
    ir::{Function, Program, Ty},
    linear::Linear,
    proof::{Comparison, Predicate, ProofStorage, Term},
};
use std::collections::BTreeMap;

pub(in super::super) fn admitted(program: &Program, callee: &Function) -> bool {
    let Some(element) = owner_element(program, callee.result) else {
        return false;
    };
    let inputs = &callee.locals[..callee.parameters];
    !callee.host_io
        && callee.reads.is_empty()
        && callee.proof.writes.is_empty()
        && callee.proof.ensures.is_some()
        && inputs.iter().filter(|&&ty| ty == callee.result).count() == 1
        && inputs
            .iter()
            .all(|&ty| ty == callee.result || super::super::bounds(ty).is_some())
        && element.words() <= 8
}

pub(in super::super) fn apply(
    program: &Program,
    callee: &Function,
    mut path: Path,
    actuals: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Values> {
    if !path.record_writes.is_empty() || !admitted(program, callee) {
        return Err(OUTSIDE.into());
    }
    let (input, original) = actuals
        .iter()
        .enumerate()
        .find_map(|(slot, value)| match value {
            Value::Storage(owner) => Some((slot, owner)),
            _ => None,
        })
        .ok_or(OUTSIDE)?;
    let (result, condition) = callee.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    let mut propositions = Vec::new();
    mandatory(condition, &mut propositions, remaining)?;
    if !propositions.iter().any(|predicate| {
        let Predicate::Compare(Comparison::Equal, a, b) = predicate else {
            return false;
        };
        (length(a, *result, false) && length(b, input, true))
            || (length(b, *result, false) && length(a, input, true))
    }) {
        return Err(OUTSIDE.into());
    }
    let Ty::Storage { element } = callee.result else {
        return Err(OUTSIDE.into());
    };
    let mut returned = original.clone();
    // Logical frame identity does not identify the physical allocation.
    // This profile has no allocation observation on the returned record owner.
    returned.capacity = path.fresh(Ty::Unsigned(64))?;
    path.facts
        .push(returned.capacity.clone().sub(returned.length.clone())?);
    let value = Value::Storage(returned);
    path.values[*result] = Some(value.clone());
    let mut ranges = Vec::new();
    for predicate in &propositions {
        let Predicate::SameElementsRange {
            destination,
            source,
            start,
            count,
            element: e,
        } = predicate
        else {
            continue;
        };
        if *e != element
            || !(place(destination, *result, false) && place(source, input, true)
                || place(source, *result, false) && place(destination, input, true))
        {
            continue;
        }
        if !coordinate_term(start, remaining)? || !coordinate_term(count, remaining)? {
            return Err(OUTSIDE.into());
        }
        let start = evaluate_term(start, &mut path, actuals, false, remaining, roots)?;
        let count = evaluate_term(count, &mut path, actuals, false, remaining, roots)?;
        ranges.push((start, count));
    }
    if ranges.len() != 2 {
        return Err(OUTSIDE.into());
    }
    let mut coordinate = None;
    let zero = Linear::constant(0);
    let one = Linear::constant(1);
    for (start, index) in &ranges {
        if *start != zero {
            continue;
        }
        let after = index.clone().add(one.clone())?;
        let rest = original.length.clone().sub(after.clone())?;
        if ranges.contains(&(after, rest)) && coordinate.replace(index.clone()).is_some() {
            return Err(OUTSIDE.into());
        }
    }
    let index = coordinate.ok_or(OUTSIDE)?;
    let shape = owner_fields(program, original.element)?;
    let mut fields = Vec::with_capacity(shape.cells.len());
    for cell in shape.cells {
        fields.push(path.fresh(cell.ok_or(OUTSIDE)?.ty)?);
    }
    store(&mut path, &original.view(), index, Value::Record(fields))?;
    let source_frames = path.source_frames;
    let mut outcomes = vec![path];
    for predicate in propositions {
        if !matches!(predicate, Predicate::Compare(..) | Predicate::Quantified(_)) {
            continue;
        }
        let mut cases = Vec::new();
        for mut path in outcomes {
            path.source_frames = matches!(predicate, Predicate::Compare(..));
            cases.extend(retain_true(
                predicate, path, actuals, false, false, remaining, roots,
            )?);
        }
        outcomes = limit(cases)?;
    }
    Ok(outcomes
        .into_iter()
        .map(|mut path| {
            path.source_frames = source_frames;
            (path, value.clone())
        })
        .collect())
}

fn mandatory<'a>(
    predicate: &'a Predicate,
    prefix: &mut Vec<&'a Predicate>,
    remaining: &mut usize,
) -> Check<()> {
    tick(remaining)?;
    match predicate {
        Predicate::And(left, right) => {
            mandatory(left, prefix, remaining)?;
            mandatory(right, prefix, remaining)?;
        }
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } if matches!(else_predicate.as_ref(), Predicate::Truth(false)) => {
            mandatory(condition, prefix, remaining)?;
            mandatory(then_predicate, prefix, remaining)?;
        }
        _ => prefix.push(predicate),
    }
    Ok(())
}

fn length(term: &Term, slot: usize, prior: bool) -> bool {
    if prior {
        matches!(term, Term::Old(previous) if matches!(previous.as_ref(), Term::Length(local) if *local == slot))
    } else {
        matches!(term, Term::Length(local) if *local == slot)
    }
}

fn place(term: &ProofStorage, slot: usize, prior: bool) -> bool {
    term.local == slot && term.offset.is_none() && term.old == prior
}

// Frame bounds may depend on extents and scalar actuals. Result cells are
// observed only after the covered region has been established.
fn coordinate_term(term: &Term, remaining: &mut usize) -> Check<bool> {
    tick(remaining)?;
    Ok(match term {
        Term::Constant(_)
        | Term::Local(_)
        | Term::Length(_)
        | Term::StorageCapacity(_)
        | Term::Field { .. } => true,
        Term::Old(previous) => coordinate_term(previous, remaining)?,
        Term::Add(left, right) | Term::Subtract(left, right) | Term::Multiply(left, right) => {
            coordinate_term(left, remaining)? && coordinate_term(right, remaining)?
        }
        _ => false,
    })
}

// One exclusive record slice is borrowed from the caller's live owner.
// The independent callee theorem describes the whole frame except for one
// coordinate and supplies each typed cell of that replacement.
#[derive(Clone, Copy)]
enum PointCell {
    Parameter(usize),
    EntryField(usize),
}

pub(in super::super) struct PointWrite {
    view: usize,
    index: usize,
    element: Ty,
    fields: Vec<PointCell>,
}

pub(in super::super) fn point_write(program: &Program, callee: &Function) -> Option<PointWrite> {
    let [view] = callee.proof.writes.as_slice() else {
        return None;
    };
    let inputs = &callee.locals[..callee.parameters];
    let Ty::Slice {
        element,
        mutable: true,
    } = *inputs.get(*view)?
    else {
        return None;
    };
    let crate::ir::Element::Record { .. } = element else {
        return None;
    };
    let fields = super::super::record_fields(program, element.ty())?;
    if callee.result != Ty::Unit
        || callee.host_io
        || !callee.proof.no_trap
        || !callee.proof.terminates
        || callee.reads != [*view]
        || callee.borrowed_result.is_some()
        || inputs
            .iter()
            .enumerate()
            .any(|(slot, &ty)| slot != *view && super::super::bounds(ty).is_none())
    {
        return None;
    }

    let (_, guarantee) = callee.proof.ensures.as_ref()?;
    let mut clauses = Vec::new();
    let mut remaining = super::super::STEPS;
    mandatory(guarantee, &mut clauses, &mut remaining).ok()?;
    let mut indices = clauses.iter().filter_map(|clause| match clause {
        Predicate::SameElementsExcept {
            local,
            index: Term::Local(slot),
            second: None,
            element: observed,
        } if local == view
            && *observed == element
            && inputs.get(*slot) == Some(&Ty::Unsigned(64)) =>
        {
            Some(*slot)
        }
        _ => None,
    });
    let index = indices.next()?;
    if indices.next().is_some() {
        return None;
    }

    let scalar_field = |selection: &Term, value: &Term| {
        let Term::RecordIndex {
            local,
            storage_offset: None,
            index: coordinate,
            record,
            offset,
            ty,
        } = selection
        else {
            return None;
        };
        if local != view
            || *record != element.ty()
            || !matches!(coordinate.as_ref(), Term::Local(slot) if *slot == index)
            || fields.get(*offset) != Some(ty)
        {
            return None;
        }
        let cell = match value {
            Term::Local(parameter) if inputs.get(*parameter) == Some(ty) => {
                PointCell::Parameter(*parameter)
            }
            Term::Old(entry) => {
                let Term::RecordIndex {
                    local,
                    storage_offset: None,
                    index,
                    record: source_record,
                    offset: field,
                    ty: source_ty,
                } = entry.as_ref()
                else {
                    return None;
                };
                let Term::Local(parameter) = index.as_ref() else {
                    return None;
                };
                if local != view
                    || record != source_record
                    || field != offset
                    || source_ty != ty
                    || inputs.get(*parameter) != Some(&Ty::Unsigned(64))
                {
                    return None;
                }
                PointCell::EntryField(*parameter)
            }
            _ => return None,
        };
        Some((*offset, cell))
    };
    let mut selected = vec![None; fields.len()];
    for clause in clauses {
        if let Predicate::Compare(Comparison::Equal, left, right) = clause
            && let Some((offset, parameter)) =
                scalar_field(left, right).or_else(|| scalar_field(right, left))
            && selected[offset].replace(parameter).is_some()
        {
            return None;
        }
    }
    Some(PointWrite {
        view: *view,
        index,
        element: element.ty(),
        fields: selected.into_iter().collect::<Option<_>>()?,
    })
}

pub(in super::super) fn apply_point(
    plan: &PointWrite,
    entry: &[Value],
    mut path: Path,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Values> {
    let view = entry.get(plan.view).ok_or(OUTSIDE)?.clone().slice()?;
    if !view.mutable
        || view.element != plan.element
        || view.offset != Linear::constant(0)
        || !path.entry_record_owners.contains_key(&view.origin)
    {
        return Err(OUTSIDE.into());
    }
    let index = entry.get(plan.index).ok_or(OUTSIDE)?.clone().scalar()?;
    path.check_index(&view, &index, roots)?;
    let mut fields = Vec::with_capacity(plan.fields.len());
    for (field, source) in plan.fields.iter().enumerate() {
        let scalar = |slot: usize| entry.get(slot).ok_or(OUTSIDE)?.clone().scalar();
        let cell = match *source {
            PointCell::Parameter(slot) => scalar(slot)?,
            PointCell::EntryField(slot) => {
                let field_type = view
                    .record_fields
                    .as_ref()
                    .and_then(|types| types.field(field))
                    .ok_or(OUTSIDE)?
                    .ty;
                path.read_record_field(&view, scalar(slot)?, field, field_type, false, roots)?
            }
        };
        fields.push(cell);
    }
    store(&mut path, &view, index, Value::Record(fields))?;
    Ok(vec![(path, Value::Scalar(Linear::constant(0)))])
}
