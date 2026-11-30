// Copyright Bret Taylor

//! Project the whole-sequence frame of an admitted moving record-owner call.

use super::{
    Check, Judgment, Key, OUTSIDE, Path, Value, Values, cell_bounds, limit, owner_product,
    retain_true, storage, tick,
};
use crate::{
    ir::{Element, Function, OwnedFields, Program, Ty},
    linear::Linear,
    proof::{Comparison, Predicate, ProofStorage, Term},
};
use std::collections::BTreeMap;

pub(super) fn admitted(program: &Program, callee: &Function) -> bool {
    move_shape(program, callee).is_some()
}

struct Return<'a> {
    tag: Option<u64>,
    guarantee: &'a Predicate,
}

struct Move<'a> {
    input: usize,
    owner: Ty,
    returns: Vec<Return<'a>>,
    empties: bool,
}

fn move_shape<'a>(program: &Program, callee: &'a Function) -> Option<Move<'a>> {
    if !callee.proof.writes.is_empty() || callee.borrowed_result.is_some() {
        return None;
    }
    let inputs = &callee.locals[..callee.parameters];
    let mut owners = inputs
        .iter()
        .enumerate()
        .filter(|(_, ty)| matches!(ty, Ty::Storage { .. }));
    let (input, &owner) = owners.next()?;
    let Ty::Storage {
        element: element @ Element::Record { .. },
    } = owner
    else {
        return None;
    };
    if owners.next().is_some()
        || super::record_writes::owner_element(program, owner).is_none()
        || !inputs
            .iter()
            .all(|&ty| ty == owner || super::bounds(ty).is_some())
    {
        return None;
    }
    let (result, formula) = callee.proof.ensures.as_ref()?;
    let empties = !callee.host_io
        && callee.result == owner
        && match formula {
            Predicate::Compare(
                Comparison::Equal,
                Term::Length(slot)
                | Term::Field {
                    local: slot,
                    offset: 1,
                    ty: Ty::Unsigned(64),
                },
                Term::Constant(0),
            ) => slot == result,
            _ => false,
        };
    let mut returns = Vec::new();
    let check = |predicate, offset| has_frame(predicate, input, *result, offset, element);
    match owner_product::layout(program, callee.result) {
        Some(OwnedFields::Tagged(variants)) => {
            let Predicate::ResultMatch {
                local,
                offset: 0,
                arms,
                ..
            } = formula
            else {
                return None;
            };
            if local != result || arms.len() != variants.len() {
                return None;
            }
            let mut selected_lane = None;
            for (tag, fields) in variants.iter().enumerate() {
                let guarantees = arms
                    .iter()
                    .find_map(|(ordinal, clause)| (*ordinal == tag as u64).then_some(clause))?;
                let lane = owner_lane(program, owner, fields, 0)?;
                if selected_lane
                    .replace(lane)
                    .is_some_and(|selected| selected != lane)
                    || !check(guarantees, Some(lane))
                {
                    return None;
                }
                returns.push(Return {
                    tag: Some(tag as u64),
                    guarantee: guarantees,
                });
            }
        }
        Some(OwnedFields::Record(fields)) => {
            let lane = owner_lane(program, owner, fields, 0)?;
            if !check(formula, Some(lane)) {
                return None;
            }
            returns.push(Return {
                tag: None,
                guarantee: formula,
            });
        }
        _ if callee.result == owner => {
            if !empties && !check(formula, None) {
                return None;
            }
            returns.push(Return {
                tag: None,
                guarantee: formula,
            });
        }
        _ => return None,
    }
    Some(Move {
        input,
        owner,
        returns,
        empties,
    })
}

fn owner_lane(program: &Program, owner: Ty, fields: &[(usize, Ty)], depth: usize) -> Option<usize> {
    if depth >= 15 {
        return None;
    }
    let mut lane = None;
    for &(base, ty) in fields {
        let offset = if ty == owner {
            base
        } else if let Some(OwnedFields::Record(fields)) = owner_product::layout(program, ty) {
            base.checked_add(owner_lane(program, owner, fields, depth + 1)?)?
        } else {
            cell_bounds(program, ty)?;
            continue;
        };
        if lane.replace(offset).is_some() {
            return None;
        }
    }
    lane
}

fn has_frame(
    predicate: &Predicate,
    input: usize,
    result: usize,
    offset: Option<usize>,
    element: Element,
) -> bool {
    let is_input =
        |place: &ProofStorage| place.local == input && place.offset.is_none() && place.old;
    let is_result =
        |place: &ProofStorage| place.local == result && place.offset == offset && !place.old;
    match predicate {
        Predicate::And(left, right) => {
            has_frame(left, input, result, offset, element)
                || has_frame(right, input, result, offset, element)
        }
        Predicate::SameElements {
            destination,
            source,
            element: actual,
        } if *actual == element => {
            is_input(destination) && is_result(source) || is_input(source) && is_result(destination)
        }
        _ => false,
    }
}

pub(super) fn apply(
    program: &Program,
    callee: &Function,
    path: Path,
    actuals: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Values> {
    let shape = move_shape(program, callee).ok_or(OUTSIDE)?;
    let input = actuals
        .get(shape.input)
        .cloned()
        .ok_or(OUTSIDE)?
        .storage()?;
    if shape.empties {
        if !path.scoped_owner {
            return Err(OUTSIDE.into());
        }
        let mut path = path;
        let mut owner = input;
        let mut discarded = owner.view();
        discarded.length = owner.capacity.clone();
        super::record_writes::invalidate_owner_view(&mut path, &discarded)?;
        owner.length = Linear::constant(0);
        return Ok(vec![(path, Value::Storage(owner))]);
    }
    if !path.record_writes.is_empty() {
        return Err(OUTSIDE.into());
    }
    let (slot, _) = callee.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    let mut outcomes = Vec::new();
    let exact_allocation = path.entry_record_owners.contains_key(&input.origin);
    if path.allocations.is_some() && !exact_allocation {
        return Err(OUTSIDE.into());
    }
    for returned in shape.returns {
        let identities = if exact_allocation { 2 } else { 1 };
        for identity in 0..identities {
            let mut path = path.clone();
            let mut owner = input.clone();
            // The admitted frame preserves contents on either allocation.
            // The full guarantee constrains which identity can be returned.
            if identity != 0 {
                owner.allocation = if let Some(allocations) = &mut path.allocations {
                    let replacement = allocations.fresh()?;
                    allocations.release(&input)?;
                    replacement
                } else {
                    owner.allocation.checked_add(identity).ok_or(OUTSIDE)?
                };
            }
            owner.capacity = path.fresh(Ty::Unsigned(64))?;
            path.facts
                .push(owner.capacity.clone().sub(owner.length.clone())?);
            let values = [(shape.owner, Value::Storage(owner))];
            let value = result_value(program, callee.result, returned.tag, &mut path, &values)?;
            path.values[*slot] = Some(value.clone());
            let paths = if exact_allocation {
                retain_true(
                    returned.guarantee,
                    path,
                    actuals,
                    false,
                    false,
                    remaining,
                    roots,
                )?
            } else {
                comparisons(returned.guarantee, vec![path], actuals, remaining, roots)?
            };
            outcomes.extend(paths.into_iter().map(|path| (path, value.clone())));
        }
    }
    limit(outcomes)
}

pub(super) fn result_value(
    program: &Program,
    ty: Ty,
    tag: Option<u64>,
    path: &mut Path,
    values: &[(Ty, Value)],
) -> Check<Value> {
    if let Some((_, value)) = values.iter().find(|(expected, _)| *expected == ty) {
        return Ok(value.clone());
    }
    if cell_bounds(program, ty).is_some() {
        return Ok(Value::from_cell(program, ty, path.fresh_cell(program, ty)?));
    }
    let fields = match (tag, owner_product::layout(program, ty)) {
        (None, Some(OwnedFields::Record(fields))) => fields,
        (Some(tag), Some(OwnedFields::Tagged(variants))) => {
            variants.get(tag as usize).ok_or(OUTSIDE)?
        }
        _ => return Err(OUTSIDE.into()),
    };
    let mut fields = fields.clone();
    fields.sort_unstable_by_key(|&(offset, _)| offset);
    let mut output = Vec::with_capacity(fields.len());
    for (offset, member) in fields {
        output.push(storage::Field {
            offset,
            ty: member,
            value: result_value(program, member, None, path, values)?,
        });
    }
    Ok(Value::OwnedStorage {
        ty,
        tag,
        fields: output,
    })
}

fn comparisons(
    predicate: &Predicate,
    paths: Vec<Path>,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Vec<Path>> {
    tick(remaining)?;
    match predicate {
        Predicate::And(left, right) => {
            let paths = comparisons(left, paths, entry, remaining, roots)?;
            comparisons(right, paths, entry, remaining, roots)
        }
        Predicate::Compare(..) => {
            let mut accepted = Vec::new();
            for path in paths {
                accepted.extend(retain_true(
                    predicate, path, entry, false, false, remaining, roots,
                )?);
            }
            limit(accepted)
        }
        _ => Ok(paths),
    }
}
