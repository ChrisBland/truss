// Copyright Bret Taylor

//! Portable semantics for the owned byte-region host primitives.

use super::{Check, LITERAL_ORIGIN, OUTSIDE, Path, SPENT, Slice, VIEW_LIMIT, Value, Values};
use crate::{host::Import, ir::Ty, linear::Linear};

const REGION_LIMIT: usize = 16;
const REGION_ORIGIN: usize = LITERAL_ORIGIN + VIEW_LIMIT;

#[derive(Clone)]
pub(super) struct Region {
    token: usize,
    pub(super) extent: Linear,
}

#[derive(Clone)]
pub(super) struct Allocation {
    extent: Option<Linear>,
    written: bool,
}

pub(super) fn view(path: &Path, region: &Region, mutable: bool, entry: bool) -> Check<Slice> {
    let available = if entry {
        path.source_frames
            && path
                .regions
                .get(region.token)
                .is_some_and(|item| !item.written)
    } else {
        live(path, region)
    };
    if !available {
        return Err(OUTSIDE.into());
    }
    Ok(Slice {
        origin: REGION_ORIGIN + region.token,
        offset: Linear::constant(0),
        length: region.extent.clone(),
        element: Ty::Unsigned(8),
        record_fields: None,
        mutable,
    })
}

pub(super) fn mark_write(path: &mut Path, origin: usize) {
    if let Some(token) = origin.checked_sub(REGION_ORIGIN)
        && let Some(item) = path.regions.get_mut(token)
    {
        item.written = true;
    }
}

pub(super) fn create(path: &mut Path, extent: Linear) -> Check<Value> {
    let token = path.regions.len();
    if token >= REGION_LIMIT {
        return Err(SPENT.into());
    }
    path.regions.push(Allocation {
        extent: Some(extent.clone()),
        written: false,
    });
    Ok(Value::Region(Region { token, extent }))
}

fn live(path: &Path, value: &Region) -> bool {
    path.regions
        .get(value.token)
        .and_then(|item| item.extent.as_ref())
        == Some(&value.extent)
}

pub(super) fn exit(path: &Path, returned: Option<&Region>) -> bool {
    let live_count = path
        .regions
        .iter()
        .filter(|item| item.extent.is_some())
        .count();
    match returned {
        Some(region) => live_count == 1 && live(path, region),
        None => live_count == 0,
    }
}

pub(super) fn host(import: Import, mut path: Path, actuals: &[Value]) -> Check<Values> {
    match (import, actuals) {
        (Import::MemoryMap, [Value::Scalar(requested)]) => {
            // The returning adapter gives either an empty owner or a fresh
            // mapping with exactly the requested extent. This conservative
            // split also covers its native size checks and allocation failure.
            let mut empty = path.clone();
            let no_mapping = create(&mut empty, Linear::constant(0))?;
            let mapping = create(&mut path, requested.clone())?;
            Ok(vec![(empty, no_mapping), (path, mapping)])
        }
        (Import::MemoryUnmap, [Value::Region(region)]) if live(&path, region) => {
            // No host call is needed for the empty owner. For a live mapping
            // the host premise is successful unmapping of its original extent.
            path.regions[region.token].extent = None;
            Ok(vec![(path, Value::Scalar(Linear::constant(0)))])
        }
        _ => Err(OUTSIDE.into()),
    }
}
