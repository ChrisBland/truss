// Copyright Bret Taylor

//! Exact chain-index facts over typed entry views and checked point writes.

use super::{
    Check, Judgment, Key, OUTSIDE, Path, Slice, Value, division, evaluate_term, prefixes,
    record_writes, slot_value, windows,
};
use crate::{
    ir::Ty,
    linear::Linear,
    proof::{ChainClaim, ChainLayout, ChainSpec, ProbeOperand},
};
use std::collections::BTreeMap;

const FACT_LIMIT: usize = 4;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Fact {
    rows: usize,
    buckets: usize,
    row_length: Linear,
    bucket_length: Linear,
    used: Linear,
    layout: ChainLayout,
    allows_empty: bool,
    row_version: (u32, u32, usize),
    version: (u32, u32, usize),
    cursor: Option<Cursor>,
}

#[derive(Clone, PartialEq, Eq)]
struct Cursor {
    key: Linear,
    home: Linear,
    link: Linear,
}

fn entry_view(
    path: &Path,
    entry: &[Value],
    operand: ProbeOperand,
    allow_write: bool,
) -> Check<Slice> {
    let value = slot_value(operand.local, path, entry, operand.old)?;
    let (view, element, mutable) = match (operand.ty, value, operand.offset) {
        (Ty::Slice { mutable, element }, Value::Slice(view), None) => (view, element, mutable),
        (Ty::Storage { element }, value @ Value::BorrowedStorageProduct(_), Some(field)) => {
            (value.storage_view(Some(field))?, element, false)
        }
        (Ty::Storage { element }, value, field) if path.scoped_owner => {
            (value.storage_view(field)?, element, allow_write)
        }
        _ => return Err(OUTSIDE.into()),
    };
    let scoped_view = path.scoped_owner
        && view.record_fields.is_some()
        && path.frame_writes.is_some()
        && !path.projected_record_havoc.contains(&view.origin);
    let tracked = if scoped_view {
        !mutable || allow_write
    } else if mutable {
        allow_write && view.mutable && record_writes::native_view(&view)
    } else {
        !view.mutable && path.immutable_slices.contains(&view.origin)
    };
    if operand.old || !tracked || view.element != element.ty() || view.offset != Linear::constant(0)
    {
        return Err(OUTSIDE.into());
    }
    Ok(view)
}

pub(super) fn retain(
    spec: &ChainSpec,
    path: &mut Path,
    entry: &[Value],
    require: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    if matches!(spec.claim, ChainClaim::Index | ChainClaim::IndexOrEmpty)
        && let (
            Ty::Storage { element: row_type },
            Ty::Storage {
                element: bucket_type,
            },
        ) = (spec.rows.ty, spec.buckets.ty)
        && let (Ok(rows), Ok(buckets)) = (
            slot_value(spec.rows.local, path, entry, spec.rows.old)?.storage_at(spec.rows.offset),
            slot_value(spec.buckets.local, path, entry, spec.buckets.old)?
                .storage_at(spec.buckets.offset),
        )
    {
        let used = evaluate_term(&spec.used, path, entry, false, remaining, roots)?;
        let zero = Linear::constant(0);
        if rows.element == row_type.ty()
            && buckets.element == bucket_type.ty()
            && windows::direct_equality(path, &used, &zero)?
            && windows::direct_equality(path, &rows.length, &zero)?
            && windows::direct_equality(path, &buckets.length, &zero)?
        {
            return Ok(());
        }
        if !path.scoped_owner {
            return Err(OUTSIDE.into());
        }
    }
    let allows_empty = matches!(spec.claim, ChainClaim::IndexOrEmpty);
    let rows = entry_view(path, entry, spec.rows, false)?;
    let buckets = entry_view(path, entry, spec.buckets, true)?;
    let used = evaluate_term(&spec.used, path, entry, false, remaining, roots)?;
    let mut fact = Fact {
        rows: rows.origin,
        buckets: buckets.origin,
        row_length: rows.length.clone(),
        bucket_length: buckets.length.clone(),
        used,
        layout: spec.layout,
        allows_empty,
        row_version: version(path, &rows),
        version: version(path, &buckets),
        cursor: None,
    };
    if matches!(
        spec.claim,
        ChainClaim::Cursor { .. } | ChainClaim::Advance { .. } | ChainClaim::Absent { .. }
    ) {
        return retain_cursor(
            spec, path, entry, require, fact, &rows, &buckets, remaining, roots,
        );
    }
    let checked = match &spec.claim {
        ChainClaim::Prepend { home } => {
            let home = evaluate_term(home, path, entry, false, remaining, roots)?;
            prepend(path, &mut fact, &rows, &buckets, &home, roots)?;
            true
        }
        ChainClaim::Refresh { index } if path.scoped_owner => {
            let index = evaluate_term(index, path, entry, false, remaining, roots)?;
            refresh(path, &fact, &rows, index, roots)?;
            true
        }
        ChainClaim::Refresh { .. } => return Err(OUTSIDE.into()),
        _ => false,
    };
    if known(path, &fact)? {
        retain_bounds(path, &fact, &buckets)?;
        return Ok(());
    }
    let zero = Linear::constant(0);
    let empty = require
        && windows::direct_equality(path, &fact.used, &zero)?
        && prefixes::record_zero_bound(path, &buckets, spec.layout.head)?;
    let unindexed = path.scoped_owner
        && allows_empty
        && windows::direct_equality(path, &fact.bucket_length, &zero)?
        && super::known_inequality(&path.facts, &fact.used)
        && super::known_inequality(
            &path.facts,
            &fact.row_length.clone().sub(fact.used.clone())?,
        );
    if require && !checked && !empty && !unindexed || path.chain_facts.len() == FACT_LIMIT {
        return Err(OUTSIDE.into());
    }
    retain_bounds(path, &fact, &buckets)?;
    path.chain_facts.push(fact);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn retain_cursor(
    spec: &ChainSpec,
    path: &mut Path,
    entry: &[Value],
    require: bool,
    mut fact: Fact,
    rows: &Slice,
    buckets: &Slice,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    if rows.mutable || buckets.mutable || rows.origin == buckets.origin || !known(path, &fact)? {
        return Err(OUTSIDE.into());
    }
    let (key, home, link) = match &spec.claim {
        ChainClaim::Cursor { key, home, link }
        | ChainClaim::Advance {
            key, home, link, ..
        } => (key, home, Some(link)),
        ChainClaim::Absent { key, home } => (key, home, None),
        _ => return Err(OUTSIDE.into()),
    };
    let key = evaluate_term(key, path, entry, false, remaining, roots)?;
    let home = evaluate_term(home, path, entry, false, remaining, roots)?;
    let link = match link {
        Some(term) => evaluate_term(term, path, entry, false, remaining, roots)?,
        None => Linear::constant(0),
    };
    let cursor = Cursor { key, home, link };
    fact.cursor = Some(cursor.clone());
    let exists = known(path, &fact)?;
    if let ChainClaim::Absent { .. } = spec.claim {
        if !exists {
            return Err(OUTSIDE.into());
        }
        return prefixes::retain_record_exclusion(
            path,
            rows,
            spec.layout.key,
            &fact.used,
            &cursor.key,
        );
    }
    if exists {
        return Ok(());
    }

    let word = Ty::Unsigned(64);
    match &spec.claim {
        ChainClaim::Cursor { .. } if require => {
            let remainder = division::observed_remainder(path, &buckets.length, 64, |input| {
                windows::direct_equality(path, input, &cursor.key)
            })?
            .ok_or(OUTSIDE)?;
            let head = path.read_record_field(
                buckets,
                cursor.home.clone(),
                spec.layout.head,
                word,
                false,
                roots,
            )?;
            if !windows::direct_equality(path, &remainder, &cursor.home)?
                || !windows::direct_equality(path, &head, &cursor.link)?
            {
                return Err(OUTSIDE.into());
            }
        }
        ChainClaim::Advance { previous, .. } => {
            let previous = evaluate_term(previous, path, entry, false, remaining, roots)?;
            let index = previous.clone().sub(Linear::constant(1))?;
            let mut prior = fact.clone();
            prior.cursor = Some(Cursor {
                link: previous,
                ..cursor.clone()
            });
            if !known(path, &prior)? {
                return Err(OUTSIDE.into());
            }
            super::record_goal(roots, &path.facts, index.clone())?;
            super::record_goal(
                roots,
                &path.facts,
                fact.used
                    .clone()
                    .sub(index.clone())?
                    .sub(Linear::constant(1))?,
            )?;
            let old_key =
                path.read_record_field(rows, index.clone(), spec.layout.key, word, false, roots)?;
            let difference = old_key.sub(cursor.key.clone())?;
            if !super::known_inequality(&path.facts, &difference.clone().sub(Linear::constant(1))?)
                && !super::known_inequality(
                    &path.facts,
                    &difference.scale(-1)?.sub(Linear::constant(1))?,
                )
            {
                return Err(OUTSIDE.into());
            }
            let next =
                path.read_record_field(buckets, index, spec.layout.next, word, false, roots)?;
            if !windows::direct_equality(path, &next, &cursor.link)? {
                return Err(OUTSIDE.into());
            }
        }
        _ => {}
    }
    if path.chain_facts.len() == FACT_LIMIT {
        return Err(OUTSIDE.into());
    }
    path.chain_facts.push(fact);
    Ok(())
}

fn retain_bounds(path: &mut Path, fact: &Fact, buckets: &Slice) -> Check<()> {
    let readonly = !buckets.mutable && path.immutable_slices.contains(&buckets.origin);
    if !path.scoped_owner && (fact.allows_empty || !readonly) {
        return Ok(());
    }
    let mut retain = |constraint: Linear| {
        if !super::known_inequality(&path.facts, &constraint) {
            path.facts.push(constraint);
        }
    };
    retain(fact.used.clone());
    retain(fact.row_length.clone().sub(fact.used.clone())?);
    if !fact.allows_empty {
        retain(fact.bucket_length.clone().sub(fact.used.clone())?);
        if readonly {
            prefixes::retain_chain_bounds(
                path,
                buckets,
                fact.layout.head,
                fact.layout.next,
                &fact.used,
            )?;
        }
    }
    Ok(())
}

// The certified index is unaffected by replacing the value at one
// position while retaining its original key and all links.
fn refresh(
    path: &mut Path,
    current: &Fact,
    rows: &Slice,
    index: Linear,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    if !path.source_frames
        || path.frame_writes.is_none()
        || current.rows == current.buckets
        || current.row_version != (0, 0, 1)
        || !record_writes::only_points(path, rows.origin, &index, &index)?
    {
        return Err(OUTSIDE.into());
    }
    let mut prior = current.clone();
    prior.row_version = (0, 0, 0);
    if !known(path, &prior)? {
        return Err(OUTSIDE.into());
    }
    super::record_goal(
        roots,
        &path.facts,
        current
            .used
            .clone()
            .sub(index.clone())?
            .sub(Linear::constant(1))?,
    )?;
    let field = current.layout.key;
    let ty = Ty::Unsigned(64);
    let before = path.read_record_field(rows, index.clone(), field, ty, true, roots)?;
    let after = path.read_record_field(rows, index, field, ty, false, roots)?;
    if !windows::direct_equality(path, &before, &after)? {
        return Err(OUTSIDE.into());
    }
    Ok(())
}

fn version(path: &Path, view: &Slice) -> (u32, u32, usize) {
    if !path.scoped_owner && !view.mutable {
        return (0, 0, 0);
    }
    let epoch = if record_writes::native_view(view) {
        path.record_generation
    } else {
        path.record_owner_epochs
            .get(&view.origin)
            .copied()
            .unwrap_or(0)
    };
    (
        path.record_generation,
        epoch,
        record_writes::count_writes(path, view.origin, epoch),
    )
}

// A checked chain implies numerical bounds on the exact bucket view at the
// recorded write version. The bounds may cover a smaller requested prefix.
pub(super) fn known_bucket_bound(
    path: &Path,
    buckets: &Slice,
    field: usize,
    count: &Linear,
    right: Option<&Linear>,
) -> Check<bool> {
    let current = version(path, buckets);
    let covers = |upper: &Linear, lower: &Linear| -> Check<bool> {
        Ok(super::known_inequality(
            &path.facts,
            &upper.clone().sub(lower.clone())?,
        ))
    };
    for fact in &path.chain_facts {
        if fact.buckets != buckets.origin
            || buckets.element != fact.layout.bucket.ty()
            || buckets.offset != Linear::constant(0)
            || fact.version != current
            || fact.allows_empty && !covers(&fact.bucket_length, &Linear::constant(1))?
        {
            continue;
        }
        let known = match right {
            Some(right) if field == fact.layout.head => {
                covers(&fact.bucket_length, count)? && covers(right, &fact.used)?
            }
            None if field == fact.layout.next => covers(&fact.used, count)?,
            _ => false,
        };
        if known {
            return Ok(true);
        }
    }
    Ok(false)
}

fn known(path: &Path, wanted: &Fact) -> Check<bool> {
    for before in &path.chain_facts {
        if before.rows == wanted.rows
            && before.buckets == wanted.buckets
            && before.layout == wanted.layout
            && (!before.allows_empty
                || wanted.allows_empty
                || super::known_inequality(
                    &path.facts,
                    &wanted.bucket_length.clone().sub(Linear::constant(1))?,
                ))
            && before.version == wanted.version
            && before.bucket_length == wanted.bucket_length
            && windows::direct_equality(path, &before.used, &wanted.used)?
            && preserves_rows(path, before, wanted)?
            && match (&before.cursor, &wanted.cursor) {
                (None, None) => true,
                (Some(a), Some(b)) => {
                    windows::direct_equality(path, &a.key, &b.key)?
                        && windows::direct_equality(path, &a.home, &b.home)?
                        && windows::direct_equality(path, &a.link, &b.link)?
                }
                _ => false,
            }
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn preserves_rows(path: &Path, before: &Fact, wanted: &Fact) -> Check<bool> {
    if before.row_version == wanted.row_version && before.row_length == wanted.row_length {
        return Ok(true);
    }
    let (generation, epoch, writes) = before.row_version;
    let (current_generation, current_epoch, current_writes) = wanted.row_version;
    if !path.scoped_owner
        || generation != current_generation
        || epoch != current_epoch
        || writes > current_writes
        || !super::known_inequality(
            &path.facts,
            &before.row_length.clone().sub(wanted.used.clone())?,
        )
        || !super::known_inequality(
            &path.facts,
            &wanted.row_length.clone().sub(wanted.used.clone())?,
        )
    {
        return Ok(false);
    }
    for index in record_writes::written_points_at(path, wanted.rows, epoch).skip(writes) {
        if !super::known_inequality(&path.facts, &index.clone().sub(wanted.used.clone())?) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn prepend(
    path: &mut Path,
    fact: &mut Fact,
    rows: &Slice,
    buckets: &Slice,
    home: &Linear,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    let mut prior = fact.clone();
    prior.version = (0, 0, 0);
    if !buckets.mutable
        || !path.source_frames
        || path.frame_writes.is_none()
        || path.record_generation != 0
        || !known(path, &prior)?
        || !record_writes::only_points(path, buckets.origin, &fact.used, home)?
    {
        return Err(OUTSIDE.into());
    }
    let position = fact.used.clone();
    path.check_index(rows, &position, roots)?;
    path.check_index(buckets, &position, roots)?;
    path.check_index(buckets, home, roots)?;
    let word = Ty::Unsigned(64);
    let key =
        path.read_record_field(rows, position.clone(), fact.layout.key, word, false, roots)?;
    let remainder = division::observed_remainder(path, &buckets.length, 64, |before| {
        windows::direct_equality(path, before, &key)
    })?
    .ok_or(OUTSIDE)?;
    fact.used = position.clone().add(Linear::constant(1))?;
    let head =
        path.read_record_field(buckets, home.clone(), fact.layout.head, word, false, roots)?;
    let previous =
        path.read_record_field(buckets, home.clone(), fact.layout.head, word, true, roots)?;
    let next = path.read_record_field(
        buckets,
        position.clone(),
        fact.layout.next,
        word,
        false,
        roots,
    )?;
    if !windows::direct_equality(path, &remainder, home)?
        || !windows::direct_equality(path, &head, &fact.used)?
        || !windows::direct_equality(path, &next, &previous)?
    {
        return Err(OUTSIDE.into());
    }
    if !windows::direct_equality(path, home, &position)? {
        let row_head = path.read_record_field(
            buckets,
            position.clone(),
            fact.layout.head,
            word,
            false,
            roots,
        )?;
        let old_row_head =
            path.read_record_field(buckets, position, fact.layout.head, word, true, roots)?;
        let home_link =
            path.read_record_field(buckets, home.clone(), fact.layout.next, word, false, roots)?;
        let old_home_link =
            path.read_record_field(buckets, home.clone(), fact.layout.next, word, true, roots)?;
        if !windows::direct_equality(path, &row_head, &old_row_head)?
            || !windows::direct_equality(path, &home_link, &old_home_link)?
        {
            return Err(OUTSIDE.into());
        }
    }
    Ok(())
}
