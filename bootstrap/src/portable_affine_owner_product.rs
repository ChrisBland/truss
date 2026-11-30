// Copyright Bret Taylor

//! Typed products of disjoint storage owners.

use super::{
    BorrowedStorageField, Check, Conditions, LITERAL_ORIGIN, OUTSIDE, Path, Value, cell_bounds,
    record_writes, slot_value, storage, windows,
};
use crate::{
    ir::{Element, Function, OwnedFields, Program, Ty},
    proof::{Predicate, ProofStorage},
};
use std::{collections::BTreeMap, rc::Rc};

pub(super) fn element(program: &Program, ty: Ty) -> Option<Ty> {
    storage::scalar_element(ty).or_else(|| record_writes::owner_element(program, ty))
}

pub(super) fn layout(program: &Program, ty: Ty) -> Option<&OwnedFields> {
    layout_in(program, ty, None)
}

pub(super) fn layout_in(
    program: &Program,
    ty: Ty,
    provider: Option<usize>,
) -> Option<&OwnedFields> {
    owned_layout(program, ty, provider, 0)
}

pub(super) fn scoped_record(
    program: &Program,
    ty: Ty,
    provider: Option<usize>,
) -> Option<&[(usize, Ty)]> {
    let Ty::Aggregate { id, .. } = ty else {
        return None;
    };
    if program.opaque_types.get(&id) != Some(&provider?) {
        return None;
    }
    let OwnedFields::Record(fields) = layout_in(program, ty, provider)? else {
        return None;
    };
    Some(fields)
}

// The wrapper shares no modeled storage with its imported owners.
pub(super) fn foreign_wrapper(program: &Program, ty: Ty, provider: Option<usize>) -> bool {
    let Some(OwnedFields::Record(fields)) = layout_in(program, ty, provider) else {
        return false;
    };
    let mut owners = 0;
    let mut first_owner = None;
    let mut next = 0;
    let mut fields = fields.to_vec();
    fields.sort_unstable_by_key(|&(offset, _)| offset);
    for (offset, field) in fields {
        if offset != next {
            return false;
        }
        if super::foreign_resource_in(program, provider, field) {
            if owners == 2 || first_owner == Some(field) {
                return false;
            }
            first_owner.get_or_insert(field);
            owners += 1;
        } else if cell_bounds(program, field).is_none() {
            return false;
        }
        next += field.words();
    }
    owners != 0 && next == ty.words()
}

pub(super) fn foreign_wrapper_result(program: &Program, ty: Ty, provider: Option<usize>) -> bool {
    if foreign_wrapper(program, ty, provider) {
        return true;
    }
    let Some(OwnedFields::Tagged(variants)) = layout_in(program, ty, provider) else {
        return false;
    };
    let mut has_owner = false;
    for variant in variants {
        let mut owners = 0;
        for &(_, ty) in variant {
            if foreign_wrapper(program, ty, provider) {
                owners += 1;
            } else if cell_bounds(program, ty).is_none() {
                return false;
            }
        }
        if owners > 1 {
            return false;
        }
        has_owner |= owners == 1;
    }
    has_owner
}

pub(super) fn borrowed_wrapper_fields(
    program: &Program,
    reference: Ty,
    provider: Option<usize>,
) -> Option<&[(usize, Ty)]> {
    let wrapper = reference.record_pointee()?;
    if !foreign_wrapper(program, wrapper, provider) {
        return None;
    }
    scoped_record(program, wrapper, provider)
}

pub(super) fn delegated_shared_owner(
    program: &Program,
    ty: Ty,
    provider: Option<usize>,
) -> Option<Ty> {
    let wrapper = ty.record_pointee()?;
    if ty.borrow_mutability() != Some(false) {
        return None;
    }
    let [(0, owner)] = scoped_record(program, wrapper, provider)? else {
        return None;
    };
    super::foreign_resource_in(program, provider, *owner).then_some(*owner)
}

pub(super) fn borrowed_layout<'a>(
    program: &'a Program,
    function: &Function,
    ty: Ty,
) -> Option<&'a [(usize, Ty)]> {
    let pointee = ty.record_pointee()?;
    if ty.borrow_mutability() != Some(false) {
        return None;
    }
    let fields = scoped_record(program, pointee, function.representation_scope)?;
    (fields.iter().any(|&(_, ty)| element(program, ty).is_some())
        && fields.iter().all(|&(_, ty)| {
            element(program, ty).is_some()
                || super::foreign_resource_in(program, function.representation_scope, ty)
        }))
    .then_some(fields)
}

pub(super) fn borrowed_entry(
    program: &Program,
    fields: &[(usize, Ty)],
    path: &mut Path,
    next_origin: &mut usize,
) -> Check<Value> {
    let mut views = Vec::with_capacity(fields.len());
    for &(offset, ty) in fields {
        let Some(element) = element(program, ty) else {
            continue;
        };
        let origin = *next_origin;
        if origin >= LITERAL_ORIGIN {
            return Err(OUTSIDE.into());
        }
        *next_origin += 1;
        let record = record_writes::owner_element(program, ty)
            .map(|element| record_writes::owner_fields(program, element))
            .transpose()?;
        let owner = storage::Storage::new_typed(path, origin, element, record)?;
        let mut view = owner.view();
        view.mutable = false;
        Rc::make_mut(&mut path.immutable_slices).insert(origin);
        views.push(BorrowedStorageField {
            offset,
            view,
            capacity: owner.capacity,
        });
    }
    Ok(Value::BorrowedStorageProduct(views))
}

fn owned_layout(
    program: &Program,
    ty: Ty,
    provider: Option<usize>,
    depth: usize,
) -> Option<&OwnedFields> {
    let Ty::Aggregate { id, words } = ty else {
        return None;
    };
    let binding = program.opaque_types.get(&id);
    if depth >= 15
        || (binding.is_some() || program.resource_types.contains(&id))
            && (provider.is_none() || binding != provider.as_ref())
    {
        return None;
    }
    let shape = program.owned_aggregates.get(&id)?;
    if shape.words != words {
        return None;
    }
    let product = |fields: &[(usize, Ty)]| {
        fields.iter().all(|&(_, ty)| {
            element(program, ty).is_some()
                || super::foreign_resource_in(program, provider, ty)
                || cell_bounds(program, ty).is_some()
                || super::record_fields(program, ty).is_some()
                || super::scalar_variant_layout(program, ty).is_some()
                || owned_layout(program, ty, provider, depth + 1)
                    .is_some_and(|layout| matches!(layout, OwnedFields::Record(_)))
        })
    };
    match &shape.fields {
        OwnedFields::Record(fields) if product(fields) => Some(&shape.fields),
        OwnedFields::Tagged(variants)
            if !variants.is_empty()
                && variants.len() <= 16
                && variants.iter().all(|fields| product(fields)) =>
        {
            Some(&shape.fields)
        }
        _ => None,
    }
}

#[derive(Default)]
pub(super) struct Inventory {
    pub(super) owners: usize,
    pub(super) records: usize,
    bytes: usize,
    unknown: bool,
}

pub(super) fn inventory(program: &Program, inputs: &[Ty]) -> Inventory {
    inventory_in(program, inputs, None)
}

pub(super) fn inventory_in(program: &Program, inputs: &[Ty], provider: Option<usize>) -> Inventory {
    let mut result = Inventory::default();
    for &ty in inputs {
        count(program, ty, provider, &mut result);
    }
    result
}

fn count(program: &Program, ty: Ty, provider: Option<usize>, found: &mut Inventory) {
    if matches!(ty, Ty::Storage { .. }) {
        found.owners += 1;
        found.records += usize::from(record_writes::owner_element(program, ty).is_some());
        found.bytes += usize::from(ty == storage::TYPE);
        found.unknown |= element(program, ty).is_none();
    } else if let Some(OwnedFields::Record(fields)) = layout_in(program, ty, provider) {
        for &(_, field) in fields {
            count(program, field, provider, found);
        }
    }
}

pub(super) fn admits(program: &Program, function: &Function, inventory: &Inventory) -> bool {
    function.proof.writes.is_empty()
        && inventory.bytes <= 1
        && inventory.records == 1
        && !inventory.unknown
        && layout(program, function.result).is_some()
}

// An exact owner product carries each independently tracked input origin
// once. Its nested fields or outer result tag may also carry copyable values.
pub(super) fn exact_owner_pair(
    program: &Program,
    function: &Function,
    inventory: &Inventory,
) -> bool {
    if inventory.owners != 2
        || inventory.records == 0
        || inventory.unknown
        || !function.proof.writes.is_empty()
    {
        return false;
    }
    let Some(inputs) =
        function.locals[..function.parameters]
            .iter()
            .try_fold(Vec::new(), |mut owners, &ty| {
                if element(program, ty).is_some() {
                    owners.push(ty);
                } else if cell_bounds(program, ty).is_none()
                    && ty.borrow_mutability() != Some(false)
                {
                    return None;
                }
                Some(owners)
            })
    else {
        return false;
    };
    if inputs.len() != 2 || inputs[0] == inputs[1] {
        return false;
    }
    let Some((returned, guarantee)) = &function.proof.ensures else {
        return false;
    };
    if !observes_record_identity(guarantee, *returned, function.parameters, 0) {
        return false;
    }

    fn result_owners(
        program: &Program,
        fields: &[(usize, Ty)],
        depth: usize,
        found: &mut Vec<Ty>,
    ) -> bool {
        if depth >= 15 {
            return false;
        }
        for &(_, ty) in fields {
            if element(program, ty).is_some() {
                found.push(ty);
            } else if let Some(OwnedFields::Record(nested)) = layout(program, ty)
                && !result_owners(program, nested, depth + 1, found)
            {
                return false;
            }
        }
        true
    }
    let carries_inputs = |fields: &[(usize, Ty)]| {
        let mut found = Vec::new();
        if !result_owners(program, fields, 0, &mut found) {
            return false;
        }
        found.len() == 2 && inputs.iter().all(|ty| found.contains(ty))
    };
    match layout(program, function.result) {
        Some(OwnedFields::Record(fields)) => carries_inputs(fields),
        Some(OwnedFields::Tagged(variants)) => variants.iter().all(|fields| carries_inputs(fields)),
        None => false,
    }
}

// Exact origin tracking is needed when an owner product promises a returned
// record's original physical allocation. Keep ordinary extent-only proofs in
// their existing frame, without adding assumptions to their judgments.
fn observes_record_identity(
    predicate: &Predicate,
    returned: usize,
    parameters: usize,
    depth: usize,
) -> bool {
    if depth >= 64 {
        return false;
    }
    let walks = |part| observes_record_identity(part, returned, parameters, depth + 1);
    match predicate {
        Predicate::And(left, right) => walks(left) || walks(right),
        Predicate::Conditional {
            then_predicate,
            else_predicate,
            ..
        } => walks(then_predicate) || walks(else_predicate),
        Predicate::ResultMatch { arms, .. } => arms.iter().any(|(_, part)| walks(part)),
        Predicate::SameAllocation {
            destination,
            source,
            element: Element::Record { .. },
        } => {
            let entry = |place: &ProofStorage| {
                place.old && place.offset.is_none() && place.local < parameters
            };
            let result = |place: &ProofStorage| {
                !place.old && place.offset.is_some() && place.local == returned
            };
            entry(source) && result(destination) || entry(destination) && result(source)
        }
        _ => false,
    }
}

pub(super) fn entry(
    program: &Program,
    ty: Ty,
    provider: Option<usize>,
    path: &mut Path,
    next_origin: &mut usize,
) -> Check<Value> {
    let Some(OwnedFields::Record(fields)) = layout_in(program, ty, provider) else {
        return Err(OUTSIDE.into());
    };
    let mut order = fields.clone();
    let entering_resource = scoped_record(program, ty, provider).is_some();
    order.sort_unstable_by_key(|&(offset, _)| offset);
    let mut values = Vec::with_capacity(order.len());
    for (offset, field) in order {
        let value = if super::foreign_resource_in(program, provider, field) {
            Value::ForeignOwner(path.foreign_models.fresh(program, field)?)
        } else if let Some(element) = element(program, field) {
            let origin = *next_origin;
            if origin >= super::LITERAL_ORIGIN {
                return Err(OUTSIDE.into());
            }
            *next_origin += 1;
            let fields = record_writes::owner_element(program, field)
                .map(|record| record_writes::owner_fields(program, record))
                .transpose()?;
            let record = fields.is_some();
            let owner = storage::Storage::new_typed(path, origin, element, fields)?;
            if entering_resource && record {
                path.entry_record_owners
                    .insert(origin, owner.length.clone());
            }
            Value::Storage(Box::new(owner))
        } else if let Some(fields) = super::record_fields(program, field) {
            let values = fields
                .iter()
                .map(|&ty| path.fresh_cell(program, ty))
                .collect::<Check<_>>()?;
            Value::Record(values)
        } else if cell_bounds(program, field).is_some() {
            Value::from_cell(program, field, path.fresh_cell(program, field)?)
        } else {
            entry(program, field, provider, path, next_origin)?
        };
        values.push(storage::Field {
            offset,
            ty: field,
            value,
        });
    }
    Ok(Value::OwnedStorage {
        ty,
        tag: None,
        fields: values,
    })
}

pub(super) fn return_all(entry: &[Value], result: &Value) -> bool {
    let mut expected = BTreeMap::new();
    for value in entry {
        if matches!(value, Value::Storage(_) | Value::OwnedStorage { .. })
            && !collect_owners(value, &mut expected)
        {
            return false;
        }
    }
    let mut returned = BTreeMap::new();
    collect_owners(result, &mut returned) && expected == returned
}

fn collect_owners(value: &Value, returned: &mut BTreeMap<usize, Ty>) -> bool {
    match value {
        Value::Storage(_) | Value::OpaqueStorage { .. } => super::owner_forward::token(value)
            .is_some_and(|(origin, element)| returned.insert(origin, element).is_none()),
        Value::OwnedStorage { fields, .. } => fields
            .iter()
            .all(|field| collect_owners(&field.value, returned)),
        Value::ForeignOwner(_)
        | Value::Scalar(_)
        | Value::Discriminant { .. }
        | Value::Record(_)
        | Value::Tagged { .. }
        | Value::UnobservedCopy => true,
        _ => false,
    }
}

pub(super) fn same_elements(
    path: Path,
    entry: &[Value],
    old: bool,
    destination: ProofStorage,
    source: ProofStorage,
    element: Element,
) -> Check<Conditions> {
    let a = slot_value(destination.local, &path, entry, old || destination.old)?
        .storage_at(destination.offset)?;
    let b = slot_value(source.local, &path, entry, old || source.old)?.storage_at(source.offset)?;
    if a.origin != b.origin
        || a.element != element.ty()
        || b.element != element.ty()
        || !windows::direct_equality(&path, &a.length, &b.length)?
        || !old
            && destination.old != source.old
            && (record_writes::changed(&path, a.origin)
                || matches!(a.element, Ty::Unsigned(16 | 32 | 64))
                    && !(if path.source_frames {
                        windows::word_frame_known(
                            &path,
                            a.origin,
                            &crate::linear::Linear::constant(0),
                            &a.length,
                        )?
                    } else {
                        path.call_preserved_word_allocation == Some(a.allocation)
                            && a.allocation == b.allocation
                    }))
    {
        return Err(OUTSIDE.into());
    }
    Ok(vec![(path, true)])
}
