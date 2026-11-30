// Copyright Bret Taylor

//! Typed host allocation and release transitions for independently owned storage.

use super::{Check, OUTSIDE, Path, Value, Values, owner_product, record_writes, storage};
use crate::{
    ir::{AllocationError, Element, Function, OwnedFields, Program, Ty},
    linear::Linear,
    proof::Comparison,
};
use std::collections::{BTreeMap, BTreeSet};

const FIRST_ALLOCATION: usize = super::LITERAL_ORIGIN / 2;
const MAX_ALLOCATIONS: usize = 16;

pub(super) fn fresh_origin(origin: usize) -> bool {
    (FIRST_ALLOCATION..FIRST_ALLOCATION + MAX_ALLOCATIONS).contains(&origin)
}

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Allocations {
    entry_only: bool,
    sites: usize,
    live: BTreeSet<usize>,
}

impl Allocations {
    pub(super) fn new(entry_only: bool) -> Self {
        Self {
            entry_only,
            ..Self::default()
        }
    }

    pub(super) fn entry_only(&self) -> bool {
        self.entry_only
    }

    pub(super) fn owns_fresh(&self, owner: &storage::Storage) -> bool {
        fresh_origin(owner.allocation) && self.owns_unmoved(owner)
    }

    pub(super) fn owns_unmoved(&self, owner: &storage::Storage) -> bool {
        owner.origin == owner.allocation && self.live.contains(&owner.allocation)
    }

    pub(super) fn fresh(&mut self) -> Check<usize> {
        if self.entry_only || self.sites >= MAX_ALLOCATIONS {
            return Err(OUTSIDE.into());
        }
        let id = FIRST_ALLOCATION + self.sites;
        self.sites += 1;
        self.live.insert(id);
        Ok(id)
    }

    pub(super) fn release(&mut self, owner: &storage::Storage) -> Check<()> {
        self.live
            .remove(&owner.allocation)
            .then_some(())
            .ok_or_else(|| OUTSIDE.into())
    }

    pub(super) fn reclaim(&mut self, owner: &storage::Storage) -> Check<()> {
        self.live
            .insert(owner.allocation)
            .then_some(())
            .ok_or_else(|| OUTSIDE.into())
    }

    pub(super) fn returned(&self, result: &Value) -> bool {
        fn visit(value: &Value, returned: &mut BTreeMap<usize, Ty>) -> bool {
            match value {
                Value::Storage(owner) => returned.insert(owner.allocation, owner.element).is_none(),
                Value::OwnedStorage { fields, .. } => {
                    fields.iter().all(|field| visit(&field.value, returned))
                }
                Value::ForeignOwner(_)
                | Value::Scalar(_)
                | Value::Discriminant { .. }
                | Value::Record(_)
                | Value::Tagged { .. }
                | Value::UnobservedCopy => true,
                _ => false,
            }
        }
        let mut returned = BTreeMap::new();
        visit(result, &mut returned) && returned.keys().eq(self.live.iter())
    }
}

pub(super) fn admits(program: &Program, function: &Function) -> bool {
    function.host_io
        && function.proof.writes.is_empty()
        && owner_product::layout_in(program, function.result, function.representation_scope)
            .is_some()
}

impl Allocations {
    pub(super) fn seed(&mut self, entry: &[Value]) -> Check<()> {
        for value in entry {
            self.track(value)?;
        }
        Ok(())
    }

    fn track(&mut self, value: &Value) -> Check<()> {
        match value {
            Value::Storage(owner) => {
                if !self.live.insert(owner.allocation) {
                    return Err(OUTSIDE.into());
                }
            }
            Value::OwnedStorage { fields, .. } => {
                for field in fields {
                    self.track(&field.value)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

#[allow(clippy::boxed_local)]
pub(super) fn transfer(
    mut path: Path,
    mut source: Box<storage::Storage>,
    scratch: Box<storage::Storage>,
) -> Check<(Path, Value)> {
    if scratch.allocation < FIRST_ALLOCATION
        || source.allocation == scratch.allocation
        || source.element != scratch.element
    {
        return Err(OUTSIDE.into());
    }
    let allocations = path.allocations.as_mut().ok_or(OUTSIDE)?;
    if !allocations.live.contains(&scratch.allocation) {
        return Err(OUTSIDE.into());
    }
    allocations.release(&source)?;
    source.capacity = scratch.capacity;
    source.allocation = scratch.allocation;
    Ok((path, Value::Storage(source)))
}

pub(super) fn allocate(
    program: &Program,
    path: Path,
    result: Ty,
    element: Element,
    error: Ty,
    requested: Linear,
) -> Check<Values> {
    let ty = Ty::Storage { element };
    let Some(OwnedFields::Tagged(variants)) = owner_product::layout(program, result) else {
        return Err(OUTSIDE.into());
    };
    if variants.as_slice() != [vec![(1, ty)], vec![(1, error)]]
        || super::enum_maximum(program, error) != Some(1)
        || owner_product::element(program, ty) != Some(element.ty())
    {
        return Err(OUTSIDE.into());
    }
    let maximum = Linear::constant(i128::from(element.allocation_capacity().ok_or(OUTSIDE)?));
    let extent = requested
        .clone()
        .scale(element.bytes().ok_or(OUTSIDE)? as i128)?;
    let fields = record_writes::owner_element(program, ty)
        .map(|record| record_writes::owner_fields(program, record))
        .transpose()?;
    let mut results = Vec::new();
    for (path, allowed) in super::compare(path, requested.clone(), maximum, Comparison::LessEqual)?
    {
        if !allowed {
            results.push(failed(
                path,
                result,
                error,
                AllocationError::SizeOverflow,
                &extent,
            )?);
            continue;
        }
        if let Some(exhausted) = path
            .clone()
            .fact(requested.clone().sub(Linear::constant(1))?)?
        {
            results.push(failed(
                exhausted,
                result,
                error,
                AllocationError::OutOfMemory,
                &extent,
            )?);
        }
        let mut success = path;
        let id = success.allocations.as_mut().ok_or(OUTSIDE)?.fresh()?;
        let owner = storage::Storage::empty(id, requested.clone(), element.ty(), fields.clone());
        results.push((
            success,
            tagged(result, 0, ty, Value::Storage(Box::new(owner))),
        ));
    }
    Ok(results)
}

fn failed(
    mut path: Path,
    result: Ty,
    error: Ty,
    reason: AllocationError,
    extent: &Linear,
) -> Check<(Path, Value)> {
    let origin = path.fresh_in_range(reason as i128, reason as i128)?;
    path.allocation_rejections
        .insert(origin.clone(), Some(extent.clone()));
    let value = Value::Discriminant {
        ty: error,
        ordinal: origin,
    };
    Ok((path, tagged(result, 1, error, value)))
}

fn tagged(result: Ty, tag: u64, ty: Ty, value: Value) -> Value {
    Value::OwnedStorage {
        ty: result,
        tag: Some(tag),
        fields: vec![storage::Field {
            offset: 1,
            ty,
            value,
        }],
    }
}

pub(super) fn entry_bounds(value: &Value, facts: &mut Vec<Linear>) -> Check<()> {
    match value {
        Value::Storage(owner) => {
            let ty = owner.element;
            let elem = match ty {
                Ty::Unsigned(bits) => Element::Unsigned(bits),
                Ty::Aggregate { id, words } => Element::Record { id, words },
                _ => return Err(OUTSIDE.into()),
            };
            let maximum = i128::from(elem.allocation_capacity().ok_or(OUTSIDE)?);
            facts.push(Linear::constant(maximum).sub(owner.capacity.clone())?);
        }
        Value::OwnedStorage { fields, .. } => {
            for field in fields {
                entry_bounds(&field.value, facts)?;
            }
        }
        _ => {}
    }
    Ok(())
}
