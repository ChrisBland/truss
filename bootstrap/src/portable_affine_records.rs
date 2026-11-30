// Copyright Bret Taylor

//! Symbolic cells for borrowed records with flat scalar fields.

use std::collections::BTreeMap;

use super::{
    Check, Conditions, OUTSIDE, Path, Slice, Value, compare, foreign_models, limit, literal_array,
    record_cell_bounds, slot_value, windows,
};
use crate::{
    ir::{Program, Ty},
    linear::Linear,
    proof::Comparison,
};

#[derive(Clone)]
pub(super) struct Reference {
    pub(super) origin: usize,
    pub(super) mutable: bool,
    pub(super) local: bool,
    pub(super) types: Vec<Ty>,
    pub(super) foreign: BTreeMap<usize, foreign_models::Owner>,
    sole_byte_length: Option<usize>,
    ranges: Vec<(i128, i128)>,
    initial: Vec<Linear>,
}

impl Reference {
    pub(super) fn whole_bytes(&self) -> Option<Slice> {
        Some(Slice {
            origin: self.origin,
            offset: Linear::constant(0),
            length: Linear::constant(self.sole_byte_length? as i128),
            element: Ty::Unsigned(8),
            record_fields: None,
            mutable: self.mutable,
        })
    }
}

pub(super) fn entry(
    program: &Program,
    path: &mut Path,
    origin: usize,
    ty: Ty,
    types: &[Ty],
    owner_fields: Option<&[(usize, Ty)]>,
) -> Check<Value> {
    let initial = types
        .iter()
        .map(|&ty| {
            if matches!(ty, Ty::Array { .. } | Ty::Unit) {
                Ok(Linear::constant(0))
            } else {
                path.fresh_cell(program, ty)
            }
        })
        .collect::<Check<Vec<_>>>()?;
    // The opaque carrier words are holes in the scalar model. A loan targets
    // the exact typed member at its declared offset.
    let mut foreign = BTreeMap::new();
    for &(offset, member) in owner_fields.unwrap_or_default() {
        if types.get(offset) == Some(&Ty::Unit) {
            foreign.insert(offset, path.foreign_models.fresh(program, member)?);
        }
    }
    path.borrowed_records.insert(origin, initial.clone());
    Ok(Value::Reference(Reference {
        origin,
        mutable: ty.borrow_mutability().ok_or(OUTSIDE)?,
        local: false,
        types: types.to_vec(),
        foreign,
        sole_byte_length: ty.record_pointee().and_then(|pointee| {
            let Ty::Aggregate { id, .. } = pointee else {
                return None;
            };
            if !program.opaque_types.contains_key(&id) {
                return None;
            }
            let [(0, field)] = program.direct_record_fields.get(&id)?.as_slice() else {
                return None;
            };
            let (element, length) = literal_array(*field)?;
            (element == Ty::Unsigned(8)).then_some(length)
        }),
        ranges: types
            .iter()
            .map(|&ty| {
                if matches!(ty, Ty::Array { .. } | Ty::Unit) {
                    Ok((0, 0))
                } else {
                    record_cell_bounds(program, ty).ok_or(OUTSIDE.into())
                }
            })
            .collect::<Check<_>>()?,
        initial,
    }))
}

pub(super) fn borrow_local(
    program: &Program,
    path: &mut Path,
    origin: usize,
    types: &[Ty],
    mutable: bool,
) -> Check<Value> {
    let Value::Record(initial) = path.value(origin)? else {
        return Err(OUTSIDE.into());
    };
    if initial.len() != types.len() {
        return Err(OUTSIDE.into());
    }
    path.borrowed_records.insert(origin, initial.clone());
    Ok(Value::Reference(Reference {
        origin,
        mutable,
        local: true,
        types: types.to_vec(),
        foreign: BTreeMap::new(),
        sole_byte_length: None,
        ranges: types
            .iter()
            .map(|&ty| record_cell_bounds(program, ty).ok_or(OUTSIDE.into()))
            .collect::<Check<_>>()?,
        initial,
    }))
}

pub(super) fn restore_local(path: &mut Path, origin: usize) -> Check<()> {
    let cells = path.borrowed_records.remove(&origin).ok_or(OUTSIDE)?;
    let local = path.values.get_mut(origin).ok_or(OUTSIDE)?;
    *local = Some(Value::Record(cells));
    Ok(())
}

pub(super) fn field(value: &Value, offset: usize, path: &Path, old: bool) -> Check<Linear> {
    let Value::Reference(reference) = value else {
        return value.field(offset);
    };
    let fields = if old {
        &reference.initial
    } else {
        path.borrowed_records
            .get(&reference.origin)
            .ok_or(OUTSIDE)?
    };
    fields.get(offset).cloned().ok_or_else(|| OUTSIDE.into())
}

pub(super) fn capture(path: &Path, value: &mut Value) -> Check<()> {
    if let Value::Reference(reference) = value {
        reference.initial = path
            .borrowed_records
            .get(&reference.origin)
            .ok_or(OUTSIDE)?
            .clone();
    }
    Ok(())
}

pub(super) fn forget(path: &mut Path, reference: &Reference) -> Check<()> {
    if !reference.mutable {
        return Err(OUTSIDE.into());
    }
    if let Some(view) = reference.whole_bytes() {
        windows::forget_view(path, view)?;
    } else if reference
        .types
        .iter()
        .any(|ty| matches!(ty, Ty::Array { .. }))
    {
        windows::forget(path, reference.origin);
    }
    let fields = reference
        .types
        .iter()
        .zip(&reference.ranges)
        .map(|(&ty, &(minimum, maximum))| {
            if matches!(ty, Ty::Array { .. } | Ty::Unit) {
                Ok(Linear::constant(0))
            } else {
                path.fresh_in_range(minimum, maximum)
            }
        })
        .collect::<Check<Vec<_>>>()?;
    path.borrowed_records.insert(reference.origin, fields);
    Ok(())
}

pub(super) fn unchanged(path: Path, entry: &[Value], slot: usize, old: bool) -> Check<Conditions> {
    let Value::Reference(reference) = slot_value(slot, &path, entry, old)? else {
        return Err(OUTSIDE.into());
    };
    let Some(Value::Reference(original)) = entry.get(slot) else {
        return Err(OUTSIDE.into());
    };
    if reference.origin != original.origin {
        return Err(OUTSIDE.into());
    }
    if old {
        return Ok(vec![(path, true)]);
    }
    if let Some(view) = reference.whole_bytes() {
        return windows::unchanged(path, &view);
    }
    if reference.mutable
        && reference
            .types
            .iter()
            .any(|ty| matches!(ty, Ty::Array { .. }))
    {
        return Err(OUTSIDE.into());
    }
    let current = path
        .borrowed_records
        .get(&reference.origin)
        .ok_or(OUTSIDE)?
        .clone();
    let mut paths = vec![(path, true)];
    for (before, after) in original.initial.iter().zip(current) {
        if *before == after {
            continue;
        }
        let mut next = Vec::new();
        for (path, equal) in paths {
            if equal {
                next.extend(compare(
                    path,
                    before.clone(),
                    after.clone(),
                    Comparison::Equal,
                )?);
            } else {
                next.push((path, false));
            }
        }
        paths = limit(next)?;
    }
    Ok(paths)
}
