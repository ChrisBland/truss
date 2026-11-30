// Copyright Bret Taylor

//! A resource representation may contain a concrete enum with a uniform
//! scalar payload. The typed ownership pass still accounts for the owner.

use super::{
    Check, OUTSIDE, Path, Value, Values, bounds, copyable_aggregate, scalar_variant_layout,
};
use crate::{
    ir::{Program, Ty},
    linear::Linear,
};

pub(super) fn payload(program: &Program, ty: Ty) -> Option<Ty> {
    if ty.words() != 2 || !copyable_aggregate(program, ty) {
        return None;
    }
    let mut shared = None;
    for variant in scalar_variant_layout(program, ty)? {
        match variant.as_slice() {
            [] => {}
            [(1, cell)] if bounds(*cell).is_some() && shared.is_none_or(|known| known == *cell) => {
                shared = Some(*cell);
            }
            _ => return None,
        }
    }
    shared
}

pub(super) fn tag_limit(program: &Program, ty: Ty) -> Option<i128> {
    payload(program, ty)?;
    Some((scalar_variant_layout(program, ty)?.len() - 1) as i128)
}

pub(super) fn cells(program: &Program, ty: Ty, value: Value) -> Check<Vec<Linear>> {
    let Value::Tagged { tag, fields } = value else {
        return Err(OUTSIDE.into());
    };
    payload(program, ty).ok_or(OUTSIDE)?;
    let variant = scalar_variant_layout(program, ty)
        .and_then(|variants| variants.get(tag as usize))
        .ok_or(OUTSIDE)?;
    let cell = if variant.is_empty() {
        Linear::constant(0)
    } else {
        fields.get(1).and_then(Clone::clone).ok_or(OUTSIDE)?
    };
    Ok(vec![Linear::constant(i128::from(tag)), cell])
}

pub(super) fn project(
    program: &Program,
    ty: Ty,
    path: Path,
    tag: Linear,
    cell: Linear,
) -> Check<Values> {
    payload(program, ty).ok_or(OUTSIDE)?;
    let variants = scalar_variant_layout(program, ty).ok_or(OUTSIDE)?;
    let mut outcomes = Vec::new();
    for (ordinal, variant) in variants.iter().enumerate() {
        let difference = tag.clone().sub(Linear::constant(ordinal as i128))?;
        if let Some(matching) = path.clone().fact(difference.clone())?
            && let Some(matching) = matching.fact(difference.scale(-1)?)?
        {
            let active = (!variant.is_empty()).then(|| cell.clone());
            outcomes.push((
                matching,
                Value::Tagged {
                    tag: ordinal as u64,
                    fields: vec![None, active],
                },
            ));
        }
    }
    Ok(outcomes)
}
