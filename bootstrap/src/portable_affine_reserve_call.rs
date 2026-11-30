// Copyright Bret Taylor

//! Instantiate a selected published storage reserve theorem at a record view.

use super::{
    Check, OUTSIDE, Path, Program, StorageMotion, Value, Values, compare, limit, record_move,
};
use crate::{
    ir::{Element, Ty},
    linear::Linear,
    proof::Comparison,
};

pub(super) fn apply(
    program: &Program,
    path: Path,
    actuals: &[Value],
    result: Ty,
    site: usize,
    motion: StorageMotion,
) -> Check<Values> {
    let Some((Value::Storage(owner), counts)) = actuals.split_first() else {
        return Err(OUTSIDE.into());
    };
    let Ty::Aggregate { id, words } = owner.element else {
        return Err(OUTSIDE.into());
    };
    let element = Element::Record { id, words };
    if !path.entry_record_owners.contains_key(&owner.origin)
        || super::record_writes::changed(&path, owner.origin)
    {
        return Err(OUTSIDE.into());
    }
    // This premise is guaranteed by the Storage constructor for this
    // abstract record's count of fixed-width record cells. No type
    // specialization, and no successful allocation, is asserted here.
    let maximum = Linear::constant(i128::from(element.allocation_capacity().ok_or(OUTSIDE)?));
    let Some(path) = path.fact(maximum.clone().sub(owner.capacity.clone())?)? else {
        return Ok(vec![]);
    };
    let owner_type = Ty::Storage { element };
    let old_value = [(owner_type, Value::Storage(owner.clone()))];
    let failed = |mut path| -> Check<(Path, Value)> {
        let result = record_move::result_value(program, result, Some(1), &mut path, &old_value)?;
        Ok((path, result))
    };
    let mut outcomes = Vec::new();
    let (extra, limit_value) = match (motion, counts) {
        (StorageMotion::Reserve, [Value::Scalar(extra), Value::Scalar(limit_value)]) => {
            (extra, limit_value)
        }
        (StorageMotion::Grow, [Value::Scalar(minimum)]) => {
            for (mut path, available) in compare(
                path,
                owner.capacity.clone(),
                minimum.clone(),
                Comparison::GreaterEqual,
            )? {
                if available {
                    let success =
                        record_move::result_value(program, result, Some(0), &mut path, &old_value)?;
                    outcomes.push((path, success));
                } else {
                    outcomes.push(failed(path.clone())?);
                    let Some(path) = path.fact(maximum.clone().sub(minimum.clone())?)? else {
                        continue;
                    };
                    outcomes.extend(grown(program, result, path, owner, minimum, site)?);
                }
            }
            return limit(outcomes);
        }
        _ => return Err(OUTSIDE.into()),
    };
    let required = owner.length.clone().add(extra.clone())?;
    for (path, cap_within) in compare(
        path,
        owner.capacity.clone(),
        limit_value.clone(),
        Comparison::LessEqual,
    )? {
        if !cap_within {
            outcomes.push(failed(path)?);
            continue;
        }
        for (mut path, available) in compare(
            path,
            owner.capacity.clone(),
            required.clone(),
            Comparison::GreaterEqual,
        )? {
            if available {
                let success =
                    record_move::result_value(program, result, Some(0), &mut path, &old_value)?;
                outcomes.push((path, success));
                continue;
            }
            // Failure must return the very same owner. An allocation's
            // returning reason is never used as a premise by this rule.
            outcomes.push(failed(path.clone())?);
            let capacity = path.fresh(Ty::Unsigned(64))?;
            let Some(path) = path.fact(capacity.clone().sub(required.clone())?)? else {
                continue;
            };
            let Some(path) = path.fact(limit_value.clone().sub(capacity.clone())?)? else {
                continue;
            };
            let Some(path) = path.fact(capacity.clone().sub(owner.capacity.clone())?)? else {
                continue;
            };
            outcomes.extend(grown(program, result, path, owner, &capacity, site)?);
        }
    }
    limit(outcomes)
}

fn grown(
    program: &Program,
    result: Ty,
    path: Path,
    owner: &super::storage::Storage,
    capacity: &Linear,
    site: usize,
) -> Check<Values> {
    let Ty::Aggregate { id, words } = owner.element else {
        return Err(OUTSIDE.into());
    };
    let ty = Ty::Storage {
        element: Element::Record { id, words },
    };
    [false, true]
        .into_iter()
        .map(|moved| {
            let mut branch = path.clone();
            let mut updated = owner.clone();
            updated.capacity = capacity.clone();
            if moved {
                updated.allocation = if let Some(allocations) = &mut branch.allocations {
                    let fresh = allocations.fresh()?;
                    allocations.release(owner)?;
                    fresh
                } else {
                    // This profile has no repeated call site.
                    super::LITERAL_ORIGIN + site
                };
            }
            let value = record_move::result_value(
                program,
                result,
                Some(0),
                &mut branch,
                &[(ty, Value::Storage(Box::new(updated)))],
            )?;
            Ok((branch, value))
        })
        .collect()
}
