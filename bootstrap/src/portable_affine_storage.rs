// Copyright Bret Taylor

//! Fixed-capacity owners with affine extents and typed element views.

use super::{Check, OUTSIDE, Path, RecordFields, Slice, Ty, Value, windows};
use crate::linear::Linear;

#[derive(Clone)]
pub(super) struct Storage {
    pub(super) origin: usize,
    pub(super) allocation: usize,
    pub(super) length: Linear,
    pub(super) capacity: Linear,
    pub(super) element: Ty,
    record_fields: Option<RecordFields>,
}

pub(super) const TYPE: Ty = Ty::Storage {
    element: crate::ir::Element::Unsigned(8),
};

pub(super) fn scalar_element(ty: Ty) -> Option<Ty> {
    match ty {
        Ty::Storage {
            element: element @ crate::ir::Element::Unsigned(8 | 16 | 32 | 64),
        } => Some(element.ty()),
        _ => None,
    }
}

impl Storage {
    pub(super) fn empty(
        origin: usize,
        capacity: Linear,
        element: Ty,
        record_fields: Option<RecordFields>,
    ) -> Self {
        Self {
            origin,
            allocation: origin,
            length: Linear::constant(0),
            capacity,
            element,
            record_fields,
        }
    }

    pub(super) fn new(path: &mut Path, origin: usize) -> Check<Self> {
        path.storage_origin = Some(origin);
        Self::new_typed(path, origin, Ty::Unsigned(8), None)
    }

    pub(super) fn new_typed(
        path: &mut Path,
        origin: usize,
        element: Ty,
        record_fields: Option<RecordFields>,
    ) -> Check<Self> {
        let capacity = path.fresh(Ty::Unsigned(64))?;
        let mut result = Self {
            origin,
            allocation: origin,
            length: Linear::constant(0),
            capacity,
            element,
            record_fields,
        };
        result.forget_current(path)?;
        Ok(result)
    }

    pub(super) fn forget_current(&mut self, path: &mut Path) -> Check<()> {
        let length = path.fresh(Ty::Unsigned(64))?;
        path.facts.push(self.capacity.clone().sub(length.clone())?);
        self.length = length;
        Ok(())
    }

    pub(super) fn view(&self) -> Slice {
        Slice {
            origin: self.origin,
            offset: Linear::constant(0),
            length: self.length.clone(),
            element: self.element,
            record_fields: self.record_fields.clone(),
            mutable: true,
        }
    }

    pub(super) fn initialize(&mut self, path: &mut Path, value: &Linear) -> Check<()> {
        if !matches!(self.element, Ty::Unsigned(8 | 16 | 32 | 64)) {
            return Err(OUTSIDE.into());
        }
        windows::store(path, self.origin, &self.length, value)?;
        self.length = self.length.clone().add(Linear::constant(1))?;
        Ok(())
    }
}

pub(super) fn initialize_cell(
    path: &mut Path,
    owner: &mut Storage,
    value: &Linear,
    roots: &mut std::collections::BTreeMap<super::Key, super::Judgment>,
) -> Check<()> {
    let room = owner
        .capacity
        .clone()
        .sub(owner.length.clone())?
        .sub(Linear::constant(1))?;
    super::record_goal(roots, &path.facts, room)?;
    for end in windows::initialized_ends(path, owner.origin)? {
        let before = owner.length.clone().sub(end)?;
        if !super::known_inequality(&path.facts, &before) {
            super::record_goal(roots, &path.facts, before.clone())?;
        }
        path.facts.push(before);
    }
    owner.initialize(path, value)
}

impl Value {
    pub(super) fn storage(self) -> Check<Box<Storage>> {
        match self {
            Self::Storage(owner) => Ok(owner),
            _ => Err(OUTSIDE.into()),
        }
    }
}

pub(super) fn owned_layout(
    program: &crate::ir::Program,
    ty: Ty,
) -> Option<&crate::ir::OwnedFields> {
    use crate::ir::OwnedFields;
    let layout = super::owner_product::layout(program, ty)?;
    let byte_owner = |fields: &[(usize, Ty)]| {
        let mut owners = 0;
        for &(_, ty) in fields {
            if ty == TYPE || owned_layout(program, ty).is_some() {
                owners += 1;
            } else if super::cell_bounds(program, ty).is_none() {
                return false;
            }
        }
        owners == 1
    };
    match layout {
        OwnedFields::Record(fields) if byte_owner(fields) => Some(layout),
        OwnedFields::Tagged(variants) if variants.iter().all(|fields| byte_owner(fields)) => {
            Some(layout)
        }
        _ => None,
    }
}

#[derive(Clone)]
pub(super) struct Field {
    pub(super) offset: usize,
    pub(super) ty: Ty,
    pub(super) value: Value,
}

fn nested_field(fields: &[Field], offset: usize) -> Option<(&Field, usize)> {
    fields.iter().find_map(|field| {
        let remaining = offset.checked_sub(field.offset)?;
        (remaining < field.ty.words()).then_some((field, remaining))
    })
}

impl Value {
    pub(super) fn storage_at(self, offset: Option<usize>) -> Check<Box<Storage>> {
        match (self, offset) {
            (Self::Storage(owner), None) => Ok(owner),
            (Self::OwnedStorage { fields, .. }, Some(offset)) => {
                let (field, remaining) = nested_field(&fields, offset).ok_or(OUTSIDE)?;
                let nested = if matches!(field.ty, Ty::Storage { .. }) && remaining == 0 {
                    None
                } else {
                    Some(remaining)
                };
                field.value.clone().storage_at(nested)
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    pub(super) fn storage_projection(&self, ty: Ty, offset: usize) -> Check<Value> {
        let Self::OwnedStorage { fields, .. } = self else {
            return Err(OUTSIDE.into());
        };
        let (field, remaining) = nested_field(fields, offset).ok_or(OUTSIDE)?;
        if remaining == 0 && field.ty == ty {
            return Ok(field.value.clone());
        }
        field.value.storage_projection(ty, remaining)
    }

    pub(super) fn take_storage_projection(&mut self, ty: Ty, offset: usize) -> Check<Value> {
        let Self::OwnedStorage { fields, .. } = self else {
            return Err(OUTSIDE.into());
        };
        let (index, remaining) = fields
            .iter()
            .enumerate()
            .find_map(|(index, field)| {
                let remaining = offset.checked_sub(field.offset)?;
                (remaining < field.ty.words()).then_some((index, remaining))
            })
            .ok_or(OUTSIDE)?;
        if remaining == 0 && fields[index].ty == ty {
            return Ok(fields.remove(index).value);
        }
        fields[index].value.take_storage_projection(ty, remaining)
    }

    pub(super) fn storage_scalar(&self, offset: usize) -> Check<Linear> {
        match self {
            Self::Storage(owner) => match offset {
                1 => Ok(owner.length.clone()),
                2 => Ok(owner.capacity.clone()),
                _ => Err(OUTSIDE.into()),
            },
            Self::OwnedStorage { tag: Some(tag), .. } if offset == 0 => {
                Ok(Linear::constant(i128::from(*tag)))
            }
            Self::OwnedStorage { fields, .. } => {
                let (field, remaining) = nested_field(fields, offset).ok_or(OUTSIDE)?;
                field.value.storage_scalar(remaining)
            }
            Self::Record(cells) => cells.get(offset).cloned().ok_or_else(|| OUTSIDE.into()),
            Self::Scalar(value) if offset == 0 => Ok(value.clone()),
            Self::Discriminant { ordinal, .. } if offset == 0 => Ok(ordinal.clone()),
            _ => Err(OUTSIDE.into()),
        }
    }
}

pub(super) fn fresh_result(
    program: &crate::ir::Program,
    ty: Ty,
    path: Path,
    source: &Storage,
    allocation: usize,
) -> Check<super::Values> {
    if let Some(element) = scalar_element(ty) {
        if source.element != element {
            return Err(OUTSIDE.into());
        }
        let mut path = path;
        let mut owner = if element == Ty::Unsigned(8) {
            Storage::new(&mut path, source.origin)?
        } else {
            Storage::new_typed(&mut path, source.origin, element, None)?
        };
        owner.allocation = allocation;
        return Ok(vec![(path, Value::Storage(Box::new(owner)))]);
    }
    let Some(layout) = owned_layout(program, ty) else {
        let mut path = path;
        let cell = path.fresh_cell(program, ty)?;
        return Ok(vec![(path, Value::from_cell(program, ty, cell))]);
    };
    use crate::ir::OwnedFields;
    let mut results = Vec::new();
    match layout {
        OwnedFields::Record(fields) => {
            results.extend(fresh_fields(
                program, &path, ty, None, fields, source, allocation,
            )?);
        }
        OwnedFields::Tagged(variants) => {
            for (tag, fields) in variants.iter().enumerate() {
                results.extend(fresh_fields(
                    program,
                    &path,
                    ty,
                    Some(tag as u64),
                    fields,
                    source,
                    allocation,
                )?);
            }
        }
    }
    super::limit(results)
}

fn fresh_fields(
    program: &crate::ir::Program,
    path: &Path,
    ty: Ty,
    tag: Option<u64>,
    members: &[(usize, Ty)],
    source: &Storage,
    allocation: usize,
) -> Check<super::Values> {
    let mut paths = vec![(path.clone(), Vec::with_capacity(members.len()))];
    for &(offset, field) in members {
        let mut next = Vec::new();
        for (path, values) in paths {
            for (path, value) in fresh_result(program, field, path, source, allocation)? {
                let mut fields = values.clone();
                fields.push(Field {
                    offset,
                    ty: field,
                    value,
                });
                next.push((path, fields));
            }
        }
        paths = super::limit(next)?;
    }
    Ok(paths
        .into_iter()
        .map(|(path, fields)| (path, Value::OwnedStorage { ty, tag, fields }))
        .collect())
}

/// Observe a rejection evidence fact for the exact typed allocation error value
/// and requested extent. Source-proved assertions must eliminate the false path.
pub(super) fn allocation_rejected(
    path: Path,
    value: &Value,
    offset: usize,
    requested: Option<Linear>,
) -> Check<super::Conditions> {
    use crate::ir::AllocationError;
    use crate::proof::Comparison;
    let Some(ordinal) = allocation_ordinal(value, offset) else {
        return Ok(vec![(path, false)]);
    };
    if let Some(known) = path.allocation_rejections.get(ordinal) {
        if requested.is_none() || requested.as_ref() == known.as_ref() {
            return Ok(vec![(path, true)]);
        }
        if let (Some(requested), Some(known)) = (&requested, known) {
            let difference = requested.clone().sub(known.clone())?;
            if super::known_inequality(&path.facts, &difference)
                && super::known_inequality(&path.facts, &difference.scale(-1)?)
            {
                return Ok(vec![(path, true)]);
            }
        }
    }
    let mut assumed = path.clone();
    assumed
        .allocation_rejections
        .insert(ordinal.clone(), requested.clone());
    let mut outcomes = vec![(path, false)];
    let Some(requested) = requested else {
        outcomes.push((assumed, true));
        return Ok(outcomes);
    };
    let limit = Linear::constant(i128::from(i64::MAX));
    for (path, overflow) in super::compare(assumed, requested.clone(), limit, Comparison::Greater)?
    {
        let tag = if overflow {
            AllocationError::SizeOverflow
        } else {
            AllocationError::OutOfMemory
        };
        let Some(path) = (if overflow {
            Some(path)
        } else {
            path.fact(requested.clone().sub(Linear::constant(1))?)?
        }) else {
            continue;
        };
        for (path, matches) in super::compare(
            path,
            ordinal.clone(),
            Linear::constant(tag as i128),
            Comparison::Equal,
        )? {
            if matches {
                outcomes.push((path, true));
            }
        }
    }
    Ok(outcomes)
}

fn allocation_ordinal(value: &Value, offset: usize) -> Option<&Linear> {
    match value {
        Value::Discriminant { ordinal, .. } if offset == 0 && !ordinal.terms.is_empty() => {
            Some(ordinal)
        }
        Value::OwnedStorage { fields, .. } => {
            let (field, remaining) = nested_field(fields, offset)?;
            allocation_ordinal(&field.value, remaining)
        }
        _ => None,
    }
}
