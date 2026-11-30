// Copyright Bret Taylor

//! One explicit, scoped stable-file capability and its length and
//! positioned-read models. Returning failures use the all-ones sentinel.

use super::{Check, OUTSIDE, Path, Slice, Value, Values, resource_fields, windows};
use crate::{
    ir::{Expr, ExprKind, Function, Program, Ty},
    linear::Linear,
    proof::Predicate,
};

pub(super) const IMAGE_ORIGIN: usize = usize::MAX;
const SIGNED_EXTENT: i128 = i64::MAX as i128;

#[derive(Clone)]
pub(super) struct StableFile {
    slot: usize,
    origin: usize,
    extent: Linear,
}

pub(super) fn seed(program: &Program, function: &Function, path: &mut Path) -> Check<()> {
    let Some(Predicate::StableFile(slot)) = function.proof.requires.first() else {
        return Ok(());
    };
    if !function.calls.is_empty() {
        return Err(OUTSIDE.into());
    }
    let ty = *function.locals.get(*slot).ok_or(OUTSIDE)?;
    let pointee = ty.record_pointee().ok_or(OUTSIDE)?;
    if *slot >= function.parameters
        || ty.borrow_mutability() != Some(false)
        || !function.reads.contains(slot)
        || resource_fields(program, function, pointee).and_then(|fields| fields.first().copied())
            != Some(Ty::Unsigned(32))
    {
        return Err(OUTSIDE.into());
    }
    let Value::Reference(reference) = path.value(*slot)? else {
        return Err(OUTSIDE.into());
    };
    let extent = path.fresh_in_range(0, SIGNED_EXTENT)?;
    path.stable_file = Some(StableFile {
        slot: *slot,
        origin: reference.origin,
        extent,
    });
    Ok(())
}

pub(super) fn extent(path: &Path, slot: usize) -> Check<Linear> {
    if !path.source_frames {
        return Err(OUTSIDE.into());
    }
    let stable = path.stable_file.as_ref().ok_or(OUTSIDE)?;
    let Value::Reference(reference) = path.value(slot)? else {
        return Err(OUTSIDE.into());
    };
    if reference.mutable || reference.origin != stable.origin {
        return Err(OUTSIDE.into());
    }
    Ok(stable.extent.clone())
}

pub(super) fn image(path: &Path, slot: usize) -> Check<Slice> {
    Ok(Slice {
        origin: IMAGE_ORIGIN,
        offset: Linear::constant(0),
        length: extent(path, slot)?,
        element: Ty::Unsigned(8),
        record_fields: None,
        mutable: false,
    })
}

pub(super) fn from_descriptor(path: &Path, descriptor: &Expr) -> Check<Linear> {
    let ExprKind::ReadBorrowedField { local, offset: 0 } = descriptor.kind else {
        return Err(OUTSIDE.into());
    };
    if descriptor.ty != Ty::Unsigned(32)
        || path
            .stable_file
            .as_ref()
            .is_none_or(|file| file.slot != local)
    {
        return Err(OUTSIDE.into());
    }
    extent(path, local)
}

pub(super) fn length(path: Path, descriptor: &Expr) -> Check<Values> {
    let length = from_descriptor(&path, descriptor)?;
    let failure = Value::Scalar(Linear::constant(i128::from(u64::MAX)));
    Ok(vec![(path.clone(), failure), (path, Value::Scalar(length))])
}

pub(super) fn read_guards(view: &Slice, offset: &Linear, extent: &Linear) -> Check<[Linear; 4]> {
    let end = offset.clone().add(view.length.clone())?;
    Ok([
        offset.clone(),
        extent.clone().sub(offset.clone())?,
        view.length.clone(),
        Linear::constant(SIGNED_EXTENT).sub(end)?,
    ])
}

// A returning pread may fail, return zero at EOF or for an empty offer, or
// report positive bytes within both the offer and the stable image. The
// successful prefix equals that precise file window. No error or partial
// result promises a frame for the rest of the writable view.
pub(super) fn read(mut path: Path, view: Slice, offset: Linear, extent: Linear) -> Check<Values> {
    windows::forget(&mut path, view.origin);
    let zero = Linear::constant(0);
    let failed = Value::Scalar(Linear::constant(i128::from(u64::MAX)));
    let mut outcomes = vec![(path.clone(), failed)];
    for distance in [view.length.clone(), extent.clone().sub(offset.clone())?] {
        if let Some(empty) = path.clone().fact(distance.clone())?
            && let Some(empty) = empty.fact(distance.scale(-1)?)?
        {
            outcomes.push((empty, Value::Scalar(zero.clone())));
        }
    }
    let count = path.fresh_in_range(1, SIGNED_EXTENT)?;
    let available = view.length.clone().sub(count.clone())?;
    let before_eof = extent.sub(offset.clone())?.sub(count.clone())?;
    if let Some(progress) = path.fact(available)?
        && let Some(mut progress) = progress.fact(before_eof)?
    {
        windows::observe_file(&mut progress, view, offset, count.clone());
        outcomes.push((progress, Value::Scalar(count)));
    }
    Ok(outcomes)
}
