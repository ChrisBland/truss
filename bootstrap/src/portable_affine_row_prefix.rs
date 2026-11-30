// Copyright Bret Taylor

//! Prefix induction for initialized records in a ranked storage loop.

use super::{
    Check, Judgment, Key, OUTSIDE, Path, Slice, Value, evaluate_term, known_inequality,
    record_goal, record_writes, slot_value, windows,
};
use crate::{
    ir::Ty,
    linear::Linear,
    proof::{PrefixProjection, RowFieldSpec, RowPrefixSpec, RowRelationSpec, RowWindowSpec},
};
use std::collections::BTreeMap;

#[derive(Clone)]
struct Field {
    view: Slice,
    begin: Linear,
    offset: usize,
    ty: Ty,
    epoch: u32,
    writes: usize,
}

#[derive(Clone)]
struct Window {
    view: Slice,
    extent: Linear,
    revision: usize,
    at: Field,
}

#[derive(Clone)]
struct CopySource {
    window: Window,
    length: Field,
}

#[derive(Clone)]
enum Relation {
    Equal(Field, Field),
    Bytes {
        destination: Window,
        source: Box<CopySource>,
    },
}

#[derive(Clone)]
pub(super) struct Fact {
    bound: Linear,
    relation: Relation,
}

#[derive(Clone)]
pub(super) struct Change {
    origin: usize,
    write: Option<windows::WriteWindow>,
}

pub(super) fn change(path: &mut Path, origin: usize, write: Option<windows::WriteWindow>) {
    if let Some(changes) = &mut path.row_changes {
        if changes.len() >= 32 {
            path.row_changes = None;
        } else {
            changes.push(Change { origin, write });
        }
    }
}

pub(super) fn restore_call(path: &mut Path, before: Option<usize>) -> Check<()> {
    let Some(before) = before else { return Ok(()) };
    let Some(changes) = &path.row_changes else {
        return Ok(());
    };
    let revision = changes.len();
    if before == revision {
        return Ok(());
    }
    for mut fact in std::mem::take(&mut path.row_prefix_facts) {
        if let Relation::Bytes {
            destination,
            source,
        } = &mut fact.relation
        {
            for window in [destination, &mut source.window] {
                if preserves(path, window, before)?
                    && windows::call_preserves_range(
                        path,
                        window.view.origin,
                        &window.view.offset,
                        &window.extent,
                    )?
                {
                    window.revision = revision;
                }
            }
        }
        path.row_prefix_facts.push(fact);
    }
    Ok(())
}

fn preserves(path: &Path, window: &Window, revision: usize) -> Check<bool> {
    let Some(changes) = path
        .row_changes
        .as_ref()
        .and_then(|changes| changes.get(window.revision..revision))
    else {
        return Ok(false);
    };
    for change in changes
        .iter()
        .filter(|change| change.origin == window.view.origin)
    {
        let Some(write) = &change.write else {
            return Ok(false);
        };
        if !windows::disjoint_range(path, write, &window.view.offset, &window.extent)? {
            return Ok(false);
        }
    }
    Ok(true)
}

// Identify an entry view with the corresponding live contents only if this
// traversal has seen no write or memory-version change on that backing.
fn entry_unchanged(path: &Path, origin: usize) -> bool {
    !record_writes::changed(path, origin)
        && path
            .row_changes
            .as_ref()
            .is_some_and(|changes| changes.iter().all(|change| change.origin != origin))
}

struct Scope<'a> {
    path: &'a mut Path,
    entry: &'a [Value],
    remaining: &'a mut usize,
    roots: &'a mut BTreeMap<Key, Judgment>,
}

pub(super) fn retain(
    spec: &RowPrefixSpec,
    path: &mut Path,
    entry: &[Value],
    require: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<()> {
    if spec.witness.is_some() || path.row_changes.is_none() {
        return Err(OUTSIDE.into());
    }
    let mut scope = Scope {
        path,
        entry,
        remaining,
        roots,
    };
    let bound = evaluate_term(
        &spec.bound,
        scope.path,
        scope.entry,
        false,
        scope.remaining,
        scope.roots,
    )?;
    if windows::direct_equality(scope.path, &bound, &Linear::constant(0))? {
        return Ok(());
    }
    let relation = match &spec.relation {
        RowRelationSpec::Equal { left, right } => {
            Relation::Equal(scope.field(left)?, scope.field(right)?)
        }
        RowRelationSpec::Bytes {
            destination,
            source,
            count,
        } => Relation::Bytes {
            destination: scope.window(destination)?,
            source: Box::new(CopySource {
                window: scope.window(source)?,
                length: scope.field(count)?,
            }),
        },
    };
    let fact = Fact { bound, relation };
    if require {
        let last = fact.bound.clone().sub(Linear::constant(1))?;
        if !scope.covers(&fact, &fact.bound)? {
            let Some(mut nonempty) = scope.path.clone().fact(last.clone())? else {
                return Ok(());
            };
            let mut sample = Scope {
                path: &mut nonempty,
                entry,
                remaining: scope.remaining,
                roots: scope.roots,
            };
            if !sample.covers(&fact, &last)? {
                return Err("row relation does not preserve its initialized prefix".into());
            }
            sample.prove_point(&fact.relation, &last)?;
        }
    }
    if scope.path.row_prefix_facts.len() >= 16 {
        return Err("portable row prefix fact budget exceeded".into());
    }
    scope.path.row_prefix_facts.push(fact);
    Ok(())
}

impl Scope<'_> {
    fn field(&mut self, source: &RowFieldSpec) -> Check<Field> {
        let PrefixProjection::Record { offset, ty, record } = source.projection else {
            return Err(OUTSIDE.into());
        };
        let base = slot_value(source.local, self.path, self.entry, source.entry)?;
        let view = match base {
            Value::Slice(view) if source.storage_offset.is_none() && !view.mutable => view,
            owner => owner.storage_at(source.storage_offset)?.view(),
        };
        if source.entry && !entry_unchanged(self.path, view.origin) {
            return Err(OUTSIDE.into());
        }
        if view.element != record
            || view
                .record_fields
                .as_ref()
                .and_then(|fields| fields.field(offset))
                .is_none_or(|field| field.ty != ty)
        {
            return Err(OUTSIDE.into());
        }
        let shift = match &source.shift {
            Some(term) => evaluate_term(
                term,
                self.path,
                self.entry,
                source.entry,
                self.remaining,
                self.roots,
            )?,
            None => Linear::constant(0),
        };
        let epoch = self
            .path
            .record_owner_epochs
            .get(&view.origin)
            .copied()
            .unwrap_or(0);
        let writes = record_writes::count_writes(self.path, view.origin, epoch);
        Ok(Field {
            view,
            begin: shift,
            offset,
            ty,
            epoch,
            writes,
        })
    }

    fn covers(&self, goal: &Fact, count: &Linear) -> Check<bool> {
        if windows::direct_equality(self.path, count, &Linear::constant(0))? {
            return Ok(true);
        }
        for prior in &self.path.row_prefix_facts {
            if known_inequality(&self.path.facts, &prior.bound.clone().sub(count.clone())?)
                && self.same_relation(&goal.relation, &prior.relation, count)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn same_prefix(&self, target: &Field, prior: &Field, count: &Linear) -> Check<bool> {
        if target.offset != prior.offset
            || target.ty != prior.ty
            || target.epoch != prior.epoch
            || target.view.origin != prior.view.origin
            || target.view.element != prior.view.element
            || target.writes < prior.writes
        {
            return Ok(false);
        }
        let start = target.view.offset.clone().add(target.begin.clone())?;
        let before = prior.view.offset.clone().add(prior.begin.clone())?;
        Ok(windows::direct_equality(self.path, &start, &before)?
            && known_inequality(&self.path.facts, &target.begin)
            && known_inequality(
                &self.path.facts,
                &target
                    .view
                    .length
                    .clone()
                    .sub(target.begin.clone())?
                    .sub(count.clone())?,
            )
            && record_writes::keeps_range(
                self.path,
                target.view.origin,
                target.epoch,
                prior.writes,
                &start,
                count,
            )?)
    }

    fn read(&mut self, field: &Field, rank: &Linear) -> Check<Linear> {
        let index = field.begin.clone().add(rank.clone())?;
        self.path.read_record_field(
            &field.view,
            index,
            field.offset,
            field.ty,
            false,
            self.roots,
        )
    }
}

impl Scope<'_> {
    fn window(&mut self, spec: &RowWindowSpec) -> Check<Window> {
        let (view, old) = windows::view(spec.sequence, self.path, self.entry, false)?;
        if (old && !entry_unchanged(self.path, view.origin))
            || view.element != Ty::Unsigned(8)
            || view.origin >= super::LITERAL_ORIGIN
        {
            return Err(OUTSIDE.into());
        }
        let extent = if let Some(term) = &spec.extent {
            evaluate_term(term, self.path, self.entry, old, self.remaining, self.roots)?
        } else {
            view.length.clone()
        };
        let revision = self.path.row_changes.as_ref().ok_or(OUTSIDE)?.len();
        Ok(Window {
            view,
            extent,
            revision,
            at: self.field(&spec.at)?,
        })
    }

    fn same_relation(&self, target: &Relation, known: &Relation, count: &Linear) -> Check<bool> {
        match (target, known) {
            (Relation::Equal(first, second), Relation::Equal(left, right)) => Ok(self
                .same_prefix(first, left, count)?
                && self.same_prefix(second, right, count)?),
            (
                Relation::Bytes {
                    destination,
                    source,
                },
                Relation::Bytes {
                    destination: known_dst,
                    source: known_src,
                },
            ) => Ok(self.same_prefix(&source.length, &known_src.length, count)?
                && self.same_window(destination, known_dst, count)?
                && self.same_window(&source.window, &known_src.window, count)?),
            _ => Ok(false),
        }
    }

    fn same_window(&self, target: &Window, known: &Window, count: &Linear) -> Check<bool> {
        Ok(target.view.origin == known.view.origin
            && windows::direct_equality(self.path, &target.view.offset, &known.view.offset)?
            && known_inequality(
                &self.path.facts,
                &target.view.length.clone().sub(target.extent.clone())?,
            )
            && known_inequality(
                &self.path.facts,
                &target.extent.clone().sub(known.extent.clone())?,
            )
            && self.same_prefix(&target.at, &known.at, count)?
            && preserves(self.path, known, target.revision)?)
    }

    fn prove_point(&mut self, relation: &Relation, rank: &Linear) -> Check<()> {
        match relation {
            Relation::Equal(left, right) => {
                let first = self.read(left, rank)?;
                let second = self.read(right, rank)?;
                let difference = first.sub(second)?;
                record_goal(self.roots, &self.path.facts, difference.clone())?;
                record_goal(self.roots, &self.path.facts, difference.scale(-1)?)
            }
            Relation::Bytes {
                destination,
                source,
            } => {
                let width = self.read(&source.length, rank)?;
                let source = &source.window;
                let first = self.read(&destination.at, rank)?;
                let second = self.read(&source.at, rank)?;
                for (window, offset) in [(destination, &first), (source, &second)] {
                    record_goal(self.roots, &self.path.facts, offset.clone())?;
                    record_goal(
                        self.roots,
                        &self.path.facts,
                        window
                            .extent
                            .clone()
                            .sub(offset.clone())?
                            .sub(width.clone())?,
                    )?;
                    record_goal(
                        self.roots,
                        &self.path.facts,
                        window.view.length.clone().sub(window.extent.clone())?,
                    )?;
                }
                let first = destination.view.offset.clone().add(first)?;
                let second = source.view.offset.clone().add(second)?;
                if !windows::known_window(
                    self.path,
                    (destination.view.origin, false, &first),
                    (source.view.origin, false, &second),
                    &width,
                )? {
                    return Err("copied row bytes do not match the certified source range".into());
                }
                Ok(())
            }
        }
    }
}
