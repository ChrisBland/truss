// Copyright Bret Taylor

//! Apply a checked call that creates or consumes typed storage owners.

use super::{
    Check, OUTSIDE, Path, Value, Values, cell_bounds, owner_product, record_writes, storage,
    storage_primitives, windows,
};
use crate::{
    ir::{Function, OwnedFields, Program, Ty},
    proof::{Predicate, ProofStorage},
    proof_budget,
};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Creates,
    Releases,
    ReplacesWord(WordMove),
}

#[derive(Clone, Copy)]
pub(super) struct WordMove {
    input: usize,
    preserved: u16,
}

#[derive(Clone, Copy)]
enum Returned<'a> {
    Fresh,
    Carried,
    Word {
        input: &'a storage::Storage,
        preserve: bool,
    },
}

pub(super) fn classify(program: &Program, callee: &Function) -> Check<Option<Mode>> {
    if !storage_primitives::admits(program, callee) || callee.proof.ensures.is_none() {
        return Ok(None);
    }
    let parameters = &callee.locals[..callee.parameters];
    let inventory = owner_product::inventory(program, parameters);
    if parameters.iter().any(|&ty| {
        owner_product::element(program, ty).is_none()
            && cell_bounds(program, ty).is_none()
            && ty.borrow_mutability() != Some(false)
    }) {
        return Ok(None);
    }
    if inventory.owners == 0 {
        return Ok(Some(Mode::Creates));
    }
    if inventory.owners == 1 {
        return Ok(word_replacement(program, callee).map(Mode::ReplacesWord));
    }
    // The checked release profile can return only the declared inputs.
    if inventory.owners != 2
        || inventory.records != 1
        || !parameters.contains(&storage::TYPE)
        || callee.calls.iter().any(|&id| {
            program
                .functions
                .get(id)
                .is_none_or(|operation| operation.host_io)
        })
    {
        return Ok(None);
    }
    let effects = proof_budget::storage_effects(&callee.body)?;
    Ok((effects.releases && !effects.allocates).then_some(Mode::Releases))
}

pub(super) fn results(
    program: &Program,
    mut path: Path,
    ty: Ty,
    actuals: &[Value],
    mode: Mode,
) -> Check<Values> {
    let returned = match mode {
        Mode::ReplacesWord(move_) => return replace_word(program, path, ty, actuals, move_),
        Mode::Creates => Returned::Fresh,
        Mode::Releases => Returned::Carried,
    };
    let mut consumed = BTreeMap::new();
    for argument in actuals {
        if let Value::Storage(owner) = argument {
            if !matches!(mode, Mode::Releases)
                || consumed.insert(owner.element, owner.as_ref()).is_some()
            {
                return Err(OUTSIDE.into());
            }
            path.allocations.as_mut().ok_or(OUTSIDE)?.release(owner)?;
            windows::forget(&mut path, owner.origin);
            if matches!(owner.element, Ty::Aggregate { .. }) {
                let epoch = path.record_owner_epochs.entry(owner.origin).or_default();
                *epoch = epoch.checked_add(1).ok_or(OUTSIDE)?;
            }
        }
    }
    match owner_product::layout(program, ty).ok_or(OUTSIDE)? {
        OwnedFields::Record(fields) => {
            let result = build(
                program,
                &mut path,
                ty,
                None,
                fields,
                &mut consumed,
                returned,
            )?;
            Ok(vec![(path, result)])
        }
        OwnedFields::Tagged(variants) => variants
            .iter()
            .enumerate()
            .map(|(tag, fields)| {
                let mut arm = path.clone();
                let result = build(
                    program,
                    &mut arm,
                    ty,
                    Some(tag as u64),
                    fields,
                    &mut consumed.clone(),
                    returned,
                )?;
                Ok((arm, result))
            })
            .collect(),
    }
}

// Every returned tag carries one word owner. Its checked postcondition
// can relate an exact payload to the original allocation and contents.
fn word_replacement(program: &Program, callee: &Function) -> Option<WordMove> {
    let (input, ty) = callee.locals[..callee.parameters]
        .iter()
        .copied()
        .enumerate()
        .find(|&(_, ty)| {
            matches!(
                storage::scalar_element(ty),
                Some(Ty::Unsigned(16 | 32 | 64))
            )
        })?;
    let OwnedFields::Tagged(variants) = owner_product::layout(program, callee.result)? else {
        return None;
    };
    let (result, condition) = callee.proof.ensures.as_ref()?;
    let Predicate::ResultMatch {
        local,
        offset: 0,
        arms,
        ..
    } = condition
    else {
        return None;
    };
    if local != result || variants.len() != arms.len() {
        return None;
    }
    let mut preserved = 0;
    for (tag, fields) in variants.iter().enumerate() {
        let mut members = Vec::new();
        owner_lanes(program, fields, 0, &mut members);
        let [(lane, returned_ty)] = members.as_slice() else {
            return None;
        };
        if *returned_ty != ty {
            return None;
        }
        let (_, arm) = arms.iter().find(|(ordinal, _)| *ordinal == tag as u64)?;
        let original = ProofStorage {
            local: input,
            offset: None,
            old: true,
        };
        let output = ProofStorage {
            local: *result,
            offset: Some(*lane),
            old: false,
        };
        if preserved_word(arm, original, output, ty) == 3 {
            preserved |= 1 << tag;
        }
    }
    (preserved != 0).then_some(WordMove { input, preserved })
}

fn owner_lanes(
    program: &Program,
    fields: &[(usize, Ty)],
    base: usize,
    owners: &mut Vec<(usize, Ty)>,
) {
    for &(offset, ty) in fields {
        if owner_product::element(program, ty).is_some() {
            owners.push((base + offset, ty));
        } else if let Some(OwnedFields::Record(nested)) = owner_product::layout(program, ty) {
            owner_lanes(program, nested, base + offset, owners);
        }
    }
}

fn preserved_word(clause: &Predicate, input: ProofStorage, output: ProofStorage, ty: Ty) -> u8 {
    let matches = |a: ProofStorage, b: ProofStorage| {
        a.local == b.local && a.offset == b.offset && a.old == b.old
    };
    let relates = |left, right, element: crate::ir::Element| {
        ty == Ty::Storage { element }
            && (matches(left, input) && matches(right, output)
                || matches(right, input) && matches(left, output))
    };
    match clause {
        Predicate::And(a, b) => {
            preserved_word(a, input, output, ty) | preserved_word(b, input, output, ty)
        }
        Predicate::SameAllocation {
            destination,
            source,
            element,
        } if relates(*destination, *source, *element) => 1,
        Predicate::SameElements {
            destination,
            source,
            element,
        } if relates(*destination, *source, *element) => 2,
        _ => 0,
    }
}

fn replace_word(
    program: &Program,
    path: Path,
    ty: Ty,
    actuals: &[Value],
    move_: WordMove,
) -> Check<Values> {
    let Some(Value::Storage(input)) = actuals.get(move_.input) else {
        return Err(OUTSIDE.into());
    };
    let Some(OwnedFields::Tagged(variants)) = owner_product::layout(program, ty) else {
        return Err(OUTSIDE.into());
    };
    let mut outcomes = Vec::new();
    for (tag, fields) in variants.iter().enumerate() {
        let mut arm = path.clone();
        let preserve = move_.preserved & (1 << tag) != 0;
        arm.call_preserved_word_allocation = preserve.then_some(input.allocation);
        if !preserve {
            let mut before = input.view();
            before.length = input.capacity.clone();
            windows::forget_view(&mut arm, before)?;
        }
        let result = build(
            program,
            &mut arm,
            ty,
            Some(tag as u64),
            fields,
            &mut BTreeMap::new(),
            Returned::Word { input, preserve },
        )?;
        outcomes.push((arm, result));
        if !preserve {
            let mut arm = path.clone();
            let mut before = input.view();
            before.length = input.capacity.clone();
            windows::forget_view(&mut arm, before)?;
            arm.allocations.as_mut().ok_or(OUTSIDE)?.release(input)?;
            let result = build(
                program,
                &mut arm,
                ty,
                Some(tag as u64),
                fields,
                &mut BTreeMap::new(),
                Returned::Fresh,
            )?;
            outcomes.push((arm, result));
        }
    }
    super::limit(outcomes)
}

fn build(
    program: &Program,
    path: &mut Path,
    ty: Ty,
    tag: Option<u64>,
    shape: &[(usize, Ty)],
    consumed: &mut BTreeMap<Ty, &storage::Storage>,
    mode: Returned<'_>,
) -> Check<Value> {
    let mut fields = Vec::with_capacity(shape.len());
    for &(offset, ty) in shape {
        let value = if let Some(element) = owner_product::element(program, ty) {
            let preserved = if let Returned::Word {
                input,
                preserve: true,
            } = mode
            {
                Some(input)
            } else {
                None
            };
            let (origin, physical) = match mode {
                Returned::Fresh => {
                    let fresh = path.allocations.as_mut().ok_or(OUTSIDE)?.fresh()?;
                    (fresh, fresh)
                }
                Returned::Carried => {
                    let prior = consumed.remove(&element).ok_or(OUTSIDE)?;
                    path.allocations.as_mut().ok_or(OUTSIDE)?.reclaim(prior)?;
                    (prior.origin, prior.allocation)
                }
                Returned::Word { input, .. } => {
                    if input.element != element {
                        return Err(OUTSIDE.into());
                    }
                    (input.origin, input.allocation)
                }
            };
            let fields = record_writes::owner_element(program, ty)
                .map(|record| record_writes::owner_fields(program, record))
                .transpose()?;
            let mut owner = if let Some(input) = preserved {
                let mut output = input.clone();
                output.capacity = path.fresh(Ty::Unsigned(64))?;
                path.facts
                    .push(output.capacity.clone().sub(output.length.clone())?);
                output
            } else {
                storage::Storage::new_typed(path, origin, element, fields)?
            };
            owner.allocation = physical;
            Value::Storage(Box::new(owner))
        } else if let Some(OwnedFields::Record(nested)) = owner_product::layout(program, ty) {
            build(program, path, ty, None, nested, consumed, mode)?
        } else if let Some(fields) = super::record_fields(program, ty) {
            let values = fields
                .iter()
                .map(|&ty| path.fresh_cell(program, ty))
                .collect::<Check<_>>()?;
            Value::Record(values)
        } else if super::scalar_variant_layout(program, ty).is_some()
            && cell_bounds(program, ty).is_none()
        {
            Value::UnobservedCopy
        } else {
            Value::from_cell(program, ty, path.fresh_cell(program, ty)?)
        };
        fields.push(storage::Field { offset, ty, value });
    }
    Ok(Value::OwnedStorage { ty, tag, fields })
}
