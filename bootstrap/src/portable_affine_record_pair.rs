// Copyright Bret Taylor

//! Model an exact checked call that returns a nominal pair of consumed record owners.

use super::{
    Check, Judgment, Key, OUTSIDE, Path, Value, Values, owner_product, retain_true, storage,
    storage_primitives,
};
use crate::{
    ir::{Element, Function, OwnedFields, Program, Ty},
    proof::{Comparison, Predicate, ProofStorage, Term},
};
use std::collections::BTreeMap;

pub(super) struct Pair {
    inputs: [Ty; 2],
    arms: Vec<Arm>,
    provider: Option<usize>,
}

struct Arm {
    tag: Option<u64>,
    ty: Ty,
    fields: Vec<(usize, Ty)>,
    keeps_contents: [bool; 2],
    keeps_allocation: [bool; 2],
    appends: [bool; 2],
}

fn identity(
    predicate: &Predicate,
    result: ProofStorage,
    entry: ProofStorage,
    element: Element,
    physical: bool,
) -> bool {
    let same = |left: ProofStorage, right: ProofStorage| {
        left.local == right.local && left.offset == right.offset && left.old == right.old
    };
    match predicate {
        Predicate::And(left, right) => {
            identity(left, result, entry, element, physical)
                || identity(right, result, entry, element, physical)
        }
        Predicate::SameAllocation {
            destination,
            source,
            element: observed,
        } if physical && *observed == element => {
            (same(*destination, result) && same(*source, entry))
                || (same(*destination, entry) && same(*source, result))
        }
        Predicate::SameElements {
            destination,
            source,
            element: observed,
        } if !physical && *observed == element => {
            (same(*destination, result) && same(*source, entry))
                || (same(*destination, entry) && same(*source, result))
        }
        _ => false,
    }
}

fn old_length(term: &Term, input: usize) -> bool {
    matches!(term, Term::Old(term) if matches!(term.as_ref(), Term::Length(slot) if *slot == input))
}

fn length_change(predicate: &Predicate, output: ProofStorage, input: usize, append: bool) -> bool {
    let result_length = |term: &Term| {
        matches!(term, Term::Field { local, offset, ty: Ty::Unsigned(64) }
        if *local == output.local && output.offset.is_some_and(|at| at + 1 == *offset))
    };
    let input_length = |term: &Term| {
        if append {
            matches!(term, Term::Add(left, right) if
            old_length(left, input) && matches!(right.as_ref(), Term::Constant(1))
            || old_length(right, input) && matches!(left.as_ref(), Term::Constant(1)))
        } else {
            old_length(term, input)
        }
    };
    match predicate {
        Predicate::And(left, right) => {
            length_change(left, output, input, append)
                || length_change(right, output, input, append)
        }
        Predicate::Compare(Comparison::Equal, left, right) => {
            result_length(left) && input_length(right) || result_length(right) && input_length(left)
        }
        _ => false,
    }
}

fn full_range(predicate: &Predicate, output: ProofStorage, input: usize, element: Element) -> bool {
    match predicate {
        Predicate::And(left, right) => {
            full_range(left, output, input, element) || full_range(right, output, input, element)
        }
        Predicate::SameElementsRange {
            destination,
            source,
            start: Term::Constant(0),
            count,
            element: observed,
        } => {
            *observed == element
                && destination.local == output.local
                && destination.offset == output.offset
                && !destination.old
                && source.local == input
                && source.offset.is_none()
                && source.old
                && old_length(count, input)
        }
        _ => false,
    }
}

fn record_leaves(
    program: &Program,
    provider: Option<usize>,
    fields: &[(usize, Ty)],
    base: usize,
    depth: usize,
    found: &mut Vec<(usize, Ty)>,
) -> Check<()> {
    if depth == 15 {
        return Err(OUTSIDE.into());
    }
    for &(offset, ty) in fields {
        let at = base.checked_add(offset).ok_or(OUTSIDE)?;
        if let Some(OwnedFields::Record(nested)) = owner_product::layout_in(program, ty, provider) {
            record_leaves(program, provider, nested, at, depth + 1, found)?;
        } else {
            found.push((at, ty));
        }
    }
    Ok(())
}

fn pack_record(
    program: &Program,
    provider: Option<usize>,
    ty: Ty,
    base: usize,
    depth: usize,
    leaves: &mut BTreeMap<usize, Value>,
) -> Check<Value> {
    if depth == 15 {
        return Err(OUTSIDE.into());
    }
    let Some(OwnedFields::Record(layout)) = owner_product::layout_in(program, ty, provider) else {
        return Err(OUTSIDE.into());
    };
    let mut fields = Vec::with_capacity(layout.len());
    for &(offset, member) in layout {
        let at = base.checked_add(offset).ok_or(OUTSIDE)?;
        let value = if matches!(
            owner_product::layout_in(program, member, provider),
            Some(OwnedFields::Record(_))
        ) {
            pack_record(program, provider, member, at, depth + 1, leaves)?
        } else {
            leaves.remove(&at).ok_or(OUTSIDE)?
        };
        fields.push(storage::Field {
            offset,
            ty: member,
            value,
        });
    }
    Ok(Value::OwnedStorage {
        ty,
        tag: None,
        fields,
    })
}

pub(super) fn plan(program: &Program, callee: &Function) -> Check<Pair> {
    plan_in(program, callee, None)
}

pub(super) fn scoped_plan(
    program: &Program,
    callee: &Function,
    provider: Option<usize>,
) -> Check<Pair> {
    if provider.is_none() || provider != callee.representation_scope {
        return Err(OUTSIDE.into());
    }
    plan_in(program, callee, provider)
}

fn plan_in(program: &Program, callee: &Function, provider: Option<usize>) -> Check<Pair> {
    if callee.parameters < 2
        || !callee.reads.is_empty()
        || !callee.proof.writes.is_empty()
        || callee.borrowed_result.is_some()
        || callee.locals[2..callee.parameters]
            .iter()
            .any(|&ty| super::bounds(ty).is_none())
    {
        return Err(OUTSIDE.into());
    }
    let inputs = [callee.locals[0], callee.locals[1]];
    if inputs[0] == inputs[1]
        || inputs
            .iter()
            .any(|&ty| super::record_writes::owner_element(program, ty).is_none())
    {
        return Err(OUTSIDE.into());
    }
    let Some(layout) = owner_product::layout_in(program, callee.result, provider) else {
        return Err(OUTSIDE.into());
    };
    let Some((result_slot, post)) = callee.proof.ensures.as_ref() else {
        return Err(OUTSIDE.into());
    };
    let arm =
        |tag: Option<u64>, ty: Ty, fields: &[(usize, Ty)], guarantee: &Predicate| -> Check<Arm> {
            let mut leaves = Vec::new();
            record_leaves(program, provider, fields, 0, 0, &mut leaves)?;
            let mut contents = [false; 2];
            let mut allocation = [false; 2];
            let mut appends = [false; 2];
            for (input, expected) in inputs.iter().enumerate() {
                let Ty::Storage { element } = *expected else {
                    return Err(OUTSIDE.into());
                };
                let mut matches = leaves.iter().filter(|(_, actual)| actual == expected);
                let (offset, _) = matches.next().ok_or(OUTSIDE)?;
                if matches.next().is_some() {
                    return Err(OUTSIDE.into());
                }
                let output = ProofStorage {
                    local: *result_slot,
                    offset: Some(usize::from(tag.is_some()) + offset),
                    old: false,
                };
                let entry = ProofStorage {
                    local: input,
                    offset: None,
                    old: true,
                };
                let keeps_prefix =
                    provider.is_some() && full_range(guarantee, output, input, element);
                appends[input] =
                    tag.is_none() && keeps_prefix && length_change(guarantee, output, input, true);
                contents[input] = identity(guarantee, output, entry, element, false)
                    || appends[input]
                    || keeps_prefix && length_change(guarantee, output, input, false);
                allocation[input] = identity(guarantee, output, entry, element, true);
            }
            if leaves
                .iter()
                .any(|(_, ty)| !inputs.contains(ty) && super::cell_bounds(program, *ty).is_none())
                || (tag == Some(1)
                    && (!contents.into_iter().all(|keep| keep)
                        || !allocation.into_iter().all(|keep| keep)))
                || (tag.is_none() && appends.into_iter().filter(|&append| append).count() != 1)
            {
                return Err(OUTSIDE.into());
            }
            Ok(Arm {
                tag,
                ty,
                fields: leaves,
                keeps_contents: contents,
                keeps_allocation: allocation,
                appends,
            })
        };
    let arms = match (layout, post) {
        (
            OwnedFields::Tagged(tags),
            Predicate::ResultMatch {
                local,
                offset: 0,
                arms,
                ..
            },
        ) if callee.parameters == 2
            && callee.host_io
            && !callee.proof.terminates
            && tags.len() == 2
            && arms.len() == 2
            && local == result_slot =>
        {
            tags.iter()
                .enumerate()
                .map(|(index, fields)| {
                    let [(1, ty)] = fields.as_slice() else {
                        return Err(OUTSIDE.into());
                    };
                    let Some(OwnedFields::Record(fields)) =
                        owner_product::layout_in(program, *ty, provider)
                    else {
                        return Err(OUTSIDE.into());
                    };
                    let tag = index as u64;
                    let (_, guarantee) = arms
                        .iter()
                        .find(|(value, _)| *value == tag)
                        .ok_or(OUTSIDE)?;
                    arm(Some(tag), *ty, fields, guarantee)
                })
                .collect::<Check<_>>()?
        }
        (OwnedFields::Record(fields), post) if provider.is_some() && !callee.host_io => {
            vec![arm(None, callee.result, fields, post)?]
        }
        _ => return Err(OUTSIDE.into()),
    };
    Ok(Pair {
        inputs,
        arms,
        provider,
    })
}

pub(super) fn results(
    program: &Program,
    path: Path,
    result: Ty,
    args: &[Value],
    plan: &Pair,
) -> Check<Values> {
    let [Value::Storage(first), Value::Storage(second), ..] = args else {
        return Err(OUTSIDE.into());
    };
    if first.allocation == second.allocation
        || first.origin == second.origin
        || [first, second].into_iter().any(|owner| {
            !path.entry_record_owners.contains_key(&owner.origin)
                && !(plan.provider.is_some()
                    && path
                        .allocations
                        .as_ref()
                        .is_some_and(|ledger| ledger.owns_fresh(owner)))
        })
    {
        return Err(OUTSIDE.into());
    }
    let input = [first, second];
    plan.arms
        .iter()
        .map(|arm| {
            let mut path = path.clone();
            let mut returned = BTreeMap::new();
            for &(offset, ty) in &arm.fields {
                let value = if let Some(index) =
                    plan.inputs.iter().position(|&element| element == ty)
                {
                    let prior = input[index];
                    let mut owner = if arm.keeps_contents[index] {
                        let mut retained = prior.as_ref().clone();
                        if arm.appends[index] {
                            let fields =
                                super::record_writes::owner_fields(program, prior.element)?;
                            let cells = fields
                                .cells
                                .iter()
                                .map(|cell| path.fresh(cell.ok_or(OUTSIDE)?.ty))
                                .collect::<Check<_>>()?;
                            super::record_writes::store(
                                &mut path,
                                &prior.view(),
                                prior.length.clone(),
                                Value::Record(cells),
                            )?;
                            retained.length =
                                retained.length.add(crate::linear::Linear::constant(1))?;
                        }
                        retained.capacity = path.fresh(Ty::Unsigned(64))?;
                        path.facts
                            .push(retained.capacity.clone().sub(retained.length.clone())?);
                        retained
                    } else {
                        let layout = super::record_writes::owner_fields(program, prior.element)?;
                        storage::Storage::new_typed(
                            &mut path,
                            prior.origin,
                            prior.element,
                            Some(layout),
                        )?
                    };
                    if arm.keeps_allocation[index] {
                        if !arm.keeps_contents[index] {
                            return Err(OUTSIDE.into());
                        }
                    } else {
                        let ledger = path.allocations.as_mut().ok_or(OUTSIDE)?;
                        ledger.release(prior)?;
                        owner.allocation = ledger.fresh()?;
                        path.uncertain_owner_allocations.insert(owner.allocation);
                        if !arm.keeps_contents[index] {
                            owner.origin = owner.allocation;
                        }
                    }
                    let value = Value::Storage(Box::new(owner));
                    storage_primitives::entry_bounds(&value, &mut path.facts)?;
                    value
                } else {
                    let value = path.fresh_cell(program, ty)?;
                    Value::from_cell(program, ty, value)
                };
                if returned.insert(offset, value).is_some() {
                    return Err(OUTSIDE.into());
                }
            }
            let product = pack_record(program, plan.provider, arm.ty, 0, 0, &mut returned)?;
            if !returned.is_empty() {
                return Err(OUTSIDE.into());
            }
            let value = if let Some(tag) = arm.tag {
                Value::OwnedStorage {
                    ty: result,
                    tag: Some(tag),
                    fields: vec![storage::Field {
                        offset: 1,
                        ty: arm.ty,
                        value: product,
                    }],
                }
            } else {
                product
            };
            Ok((path, value))
        })
        .collect()
}

pub(super) fn retain(
    predicate: &Predicate,
    path: Path,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Vec<Path>> {
    match predicate {
        Predicate::ResultMatch {
            local,
            offset: 0,
            arms,
            ..
        } => {
            let Value::OwnedStorage { tag: Some(tag), .. } = path.value(*local)? else {
                return Err(OUTSIDE.into());
            };
            let (_, selected) = arms
                .iter()
                .find(|(value, _)| *value == tag)
                .ok_or(OUTSIDE)?;
            retain(selected, path, entry, remaining, roots)
        }
        Predicate::And(left, right) => {
            let mut paths = Vec::new();
            for path in retain(left, path, entry, remaining, roots)? {
                paths.extend(retain(right, path, entry, remaining, roots)?);
            }
            super::limit(paths)
        }
        Predicate::Compare(..) => {
            retain_true(predicate, path, entry, false, false, remaining, roots)
        }
        Predicate::ChainIndex(_)
        | Predicate::SequencePrefix(_)
        | Predicate::Quantified(_)
        | Predicate::Conditional { .. }
        | Predicate::AllocationRejected { .. }
            if path.scoped_owner =>
        {
            retain_true(predicate, path, entry, false, false, remaining, roots)
        }
        _ => Ok(vec![path]),
    }
}
