// Copyright Bret Taylor

//! Compose a checked append that returns a record owner and a byte owner.

use super::{
    Check, Judgment, Key, OUTSIDE, Path, Value, Values, limit, owner_product, record_move,
    record_writes, retain_true, storage, tick, windows,
};
use crate::{
    ir::{Element, Function, OwnedFields, Program, Ty},
    linear::Linear,
    proof::{Comparison, Predicate, ProofStorage, Term},
};
use std::collections::BTreeMap;

struct Variant<'a> {
    tag: Option<u64>,
    appended: bool,
    post: &'a Predicate,
}

struct Shape<'a> {
    input: usize,
    bytes: usize,
    word: Option<(usize, Ty)>,
    owner: Ty,
    element: Element,
    lane: usize,
    variants: Vec<Variant<'a>>,
}

pub(super) fn admitted(program: &Program, callee: &Function) -> bool {
    shape(program, callee).is_some()
}

pub(super) fn carries_word_owner(program: &Program, callee: &Function) -> bool {
    shape(program, callee).is_some_and(|shape| shape.word.is_some())
}

fn shape<'a>(program: &Program, callee: &'a Function) -> Option<Shape<'a>> {
    if !callee.proof.writes.is_empty() || callee.borrowed_result.is_some() {
        return None;
    }
    let mut row = None;
    let mut bytes = None;
    let mut word = None;
    for (slot, &ty) in callee.locals[..callee.parameters].iter().enumerate() {
        if ty == storage::TYPE {
            if bytes.replace(slot).is_some() {
                return None;
            }
        } else if record_writes::owner_element(program, ty).is_some() {
            if row.replace((slot, ty)).is_some() {
                return None;
            }
        } else if matches!(
            storage::scalar_element(ty),
            Some(Ty::Unsigned(16 | 32 | 64))
        ) {
            if word.replace((slot, ty)).is_some() {
                return None;
            }
        } else if !matches!(
            ty,
            Ty::Slice {
                element: Element::Unsigned(8),
                mutable: false
            }
        ) && super::bounds(ty).is_none()
            && !super::typed_record_fields(program, callee, ty)
                .is_some_and(|fields| fields.iter().all(|&field| super::bounds(field).is_some()))
        {
            return None;
        }
    }
    let (input, owner) = row?;
    let bytes = bytes?;
    let Ty::Storage { element } = owner else {
        return None;
    };
    let (result, post) = callee.proof.ensures.as_ref()?;
    let mut found = Shape {
        input,
        bytes,
        word,
        owner,
        element,
        lane: 0,
        variants: Vec::new(),
    };
    let alternatives = match owner_product::layout(program, callee.result)? {
        OwnedFields::Record(fields) => vec![(None, fields, post)],
        OwnedFields::Tagged(variants) => {
            let Predicate::ResultMatch {
                local,
                offset: 0,
                arms,
                ..
            } = post
            else {
                return None;
            };
            if local != result || arms.len() != variants.len() {
                return None;
            }
            variants
                .iter()
                .enumerate()
                .map(|(tag, fields)| {
                    let arm = arms
                        .iter()
                        .find_map(|(ordinal, arm)| (*ordinal == tag as u64).then_some(arm))?;
                    Some((Some(tag as u64), fields, arm))
                })
                .collect::<Option<Vec<_>>>()?
        }
    };
    let mut last_lanes = None;
    for (tag, fields, arm) in alternatives {
        let mut lanes = [None; 3];
        owner_lanes(
            program,
            fields,
            owner,
            word.map(|(_, ty)| ty),
            0,
            &mut lanes,
        )?;
        let [Some(row), Some(byte), word_lane] = lanes else {
            return None;
        };
        if word.is_some() != word_lane.is_some() {
            return None;
        }
        if last_lanes
            .replace((row, byte, word_lane))
            .is_some_and(|previous| previous != (row, byte, word_lane))
        {
            return None;
        }
        found.lane = row;
        let appended = match guarantees(arm, *result, &found, 0) {
            3 => true,
            4 if tag.is_some() => false,
            _ => return None,
        };
        found.variants.push(Variant {
            tag,
            appended,
            post: arm,
        });
    }
    Some(found)
}

fn owner_lanes(
    program: &Program,
    fields: &[(usize, Ty)],
    owner: Ty,
    word: Option<Ty>,
    base: usize,
    lanes: &mut [Option<usize>; 3],
) -> Option<()> {
    for &(offset, ty) in fields {
        let offset = base.checked_add(offset)?;
        let lane = if ty == owner {
            Some(0)
        } else if ty == storage::TYPE {
            Some(1)
        } else if word == Some(ty) {
            Some(2)
        } else {
            None
        };
        if let Some(lane) = lane {
            if lanes[lane].replace(offset).is_some() {
                return None;
            }
        } else if let Some(OwnedFields::Record(fields)) = owner_product::layout(program, ty) {
            owner_lanes(program, fields, owner, word, offset, lanes)?;
        } else if super::cell_bounds(program, ty).is_none() {
            return None;
        }
    }
    Some(())
}

fn guarantees(predicate: &Predicate, result: usize, shape: &Shape<'_>, depth: usize) -> u8 {
    if depth >= 64 {
        return 0;
    }
    match predicate {
        Predicate::And(a, b) => {
            guarantees(a, result, shape, depth + 1) | guarantees(b, result, shape, depth + 1)
        }
        Predicate::Conditional {
            then_predicate,
            else_predicate,
            ..
        } if matches!(else_predicate.as_ref(), Predicate::Truth(false)) => {
            guarantees(then_predicate, result, shape, depth + 1)
        }
        Predicate::Compare(Comparison::Equal, left, right) => {
            let length = |term: &Term| {
                matches!(term, Term::Field { local, offset, ty: Ty::Unsigned(64) }
                if *local == result && *offset == shape.lane + 1)
            };
            let increment = |term: &Term| {
                matches!(term, Term::Add(a,b)
                if old_length(a,shape.input) && matches!(b.as_ref(), Term::Constant(1))
                    || old_length(b,shape.input) && matches!(a.as_ref(), Term::Constant(1)))
            };
            u8::from(length(left) && increment(right) || length(right) && increment(left))
        }
        Predicate::SameElements {
            destination,
            source,
            element,
        } if *element == shape.element => {
            let input = |p: &ProofStorage| p.local == shape.input && p.offset.is_none() && p.old;
            let output =
                |p: &ProofStorage| p.local == result && p.offset == Some(shape.lane) && !p.old;
            if input(destination) && output(source) || input(source) && output(destination) {
                4
            } else {
                0
            }
        }
        Predicate::SameElementsRange {
            destination,
            source,
            start: Term::Constant(0),
            count,
            element,
        } if *element == shape.element && old_length(count, shape.input) => {
            let input = |p: &ProofStorage| p.local == shape.input && p.offset.is_none() && p.old;
            let output =
                |p: &ProofStorage| p.local == result && p.offset == Some(shape.lane) && !p.old;
            if input(destination) && output(source) || input(source) && output(destination) {
                2
            } else {
                0
            }
        }
        _ => 0,
    }
}

fn old_length(term: &Term, input: usize) -> bool {
    matches!(term, Term::Old(p) if matches!(p.as_ref(), Term::Length(local) if *local == input))
}

pub(super) fn apply(
    program: &Program,
    callee: &Function,
    path: Path,
    actuals: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Values> {
    if !path.record_writes.is_empty() {
        return Err(OUTSIDE.into());
    }
    let shape = shape(program, callee).ok_or(OUTSIDE)?;
    let original = actuals
        .get(shape.input)
        .cloned()
        .ok_or(OUTSIDE)?
        .storage()?;
    let bytes = actuals
        .get(shape.bytes)
        .cloned()
        .ok_or(OUTSIDE)?
        .storage()?;
    let (result, _) = callee.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    let prior = windows::CallFacts::capture(&path);
    let mut path = path;
    path.call_preserved_ranges = Some(Vec::new());
    let mut observed = bytes.view();
    observed.length = bytes.capacity.clone();
    windows::forget_view(&mut path, observed)?;
    let word = if let Some((slot, ty)) = shape.word {
        let owner = actuals.get(slot).cloned().ok_or(OUTSIDE)?.storage()?;
        let mut observed = owner.view();
        observed.length = owner.capacity.clone();
        windows::forget_view(&mut path, observed)?;
        Some((ty, owner))
    } else {
        None
    };
    let mut outcomes = Vec::new();
    for variant in shape.variants {
        let mut path = path.clone();
        let mut owner = original.clone();
        let index = owner.length.clone();
        if variant.appended {
            owner.length = index.clone().add(Linear::constant(1))?;
        }
        owner.capacity = path.fresh(Ty::Unsigned(64))?;
        path.facts
            .push(owner.capacity.clone().sub(owner.length.clone())?);
        if variant.appended {
            let fields = record_writes::owner_fields(program, owner.element)?;
            let row = fields
                .cells
                .iter()
                .map(|cell| path.fresh(cell.ok_or(OUTSIDE)?.ty))
                .collect::<Check<_>>()?;
            record_writes::store(&mut path, &original.view(), index, Value::Record(row))?;
        }
        // A host call can replace each physical allocation independently.
        // The retained postcondition constrains those choices.
        let changes = if callee.host_io { 2 } else { 1 };
        let byte_choices = if word.is_some() && !callee.host_io {
            1
        } else {
            2
        };
        let word_choices = if word.is_some() { changes } else { 1 };
        for row_motion in 0..changes {
            for byte_motion in 0..byte_choices {
                for word_motion in 0..word_choices {
                    tick(remaining)?;
                    let mut path = path.clone();
                    let mut rows = owner.clone();
                    move_allocation(&mut path, &mut rows, row_motion)?;
                    let mut output = storage::Storage::new(&mut path, bytes.origin)?;
                    output.allocation = bytes.allocation;
                    move_allocation(&mut path, &mut output, byte_motion)?;
                    let mut storage_values = vec![
                        (shape.owner, Value::Storage(rows)),
                        (storage::TYPE, Value::Storage(Box::new(output))),
                    ];
                    if let Some((ty, word)) = &word {
                        let mut updated = word.clone();
                        if word_motion != 0 {
                            updated.capacity = path.fresh(Ty::Unsigned(64))?;
                        }
                        updated.forget_current(&mut path)?;
                        move_allocation(&mut path, &mut updated, word_motion)?;
                        storage_values.push((*ty, Value::Storage(updated)));
                    }
                    let value = record_move::result_value(
                        program,
                        callee.result,
                        variant.tag,
                        &mut path,
                        &storage_values,
                    )?;
                    path.values[*result] = Some(value.clone());
                    for mut path in
                        retain_true(variant.post, path, actuals, false, false, remaining, roots)?
                    {
                        if let Some(prior) = &prior {
                            prior.restore(&mut path)?;
                        }
                        outcomes.push((path, value.clone()));
                    }
                }
            }
        }
    }
    limit(outcomes)
}

fn move_allocation(path: &mut Path, owner: &mut storage::Storage, motion: usize) -> Check<()> {
    if motion != 0 {
        owner.allocation = if let Some(allocations) = &mut path.allocations {
            let replacement = allocations.fresh()?;
            allocations.release(owner)?;
            replacement
        } else {
            owner.allocation.checked_add(motion).ok_or(OUTSIDE)?
        };
    }
    Ok(())
}
