// Copyright Bret Taylor

// A checked call's guarded facts can remain dormant until its caller
// establishes the guard using the same immutable observations and values.
use super::{Check, Judgment, Key, Path, Value, known_inequality, limit, retain_true};
use crate::{
    ir::Ty,
    linear::Linear,
    proof::{Comparison, Predicate, Term},
};
use std::collections::BTreeMap;

const CLAUSE_LIMIT: usize = 32;
const ATOM_LIMIT: usize = 160;
const GUARD_DEPTH: usize = 8;

#[derive(Clone)]
struct Read {
    origin: usize,
    index: Linear,
}

#[derive(Clone)]
enum Operand {
    Scalar(Linear),
    Byte(Read),
}

#[derive(Clone)]
struct Atom {
    relation: Comparison,
    left: Operand,
    right: Operand,
}

#[derive(Clone)]
pub(super) struct Fact {
    conditions: Vec<Atom>,
    consequence: Atom,
}

fn scalar(path: &Path, term: &Term) -> Option<Linear> {
    match term {
        Term::Constant(value) => Some(Linear::constant(*value)),
        Term::Local(slot) => path.value(*slot).ok()?.scalar().ok(),
        Term::Length(slot) => path.value(*slot).ok()?.extent().ok(),
        Term::Field { local, offset, .. } => field(path, *local, *offset),
        Term::Add(left, right) => scalar(path, left)?.add(scalar(path, right)?).ok(),
        Term::Subtract(left, right) => scalar(path, left)?.sub(scalar(path, right)?).ok(),
        _ => None,
    }
}

fn field(path: &Path, local: usize, offset: usize) -> Option<Linear> {
    let Value::Record(fields) = path.value(local).ok()? else {
        return None;
    };
    fields.get(offset).cloned()
}

fn read(path: &Path, term: &Term) -> Option<Read> {
    let Term::Index {
        local,
        index,
        ty: Ty::Unsigned(8),
    } = term
    else {
        return None;
    };
    let slice = path.value(*local).ok()?.slice().ok()?;
    if slice.mutable || slice.element != Ty::Unsigned(8) {
        return None;
    }
    Some(Read {
        origin: slice.origin,
        index: slice.offset.add(scalar(path, index)?).ok()?,
    })
}

fn operand(path: &Path, term: &Term) -> Option<Operand> {
    read(path, term)
        .map(Operand::Byte)
        .or_else(|| scalar(path, term).map(Operand::Scalar))
}

fn boolean(path: &Path, predicate: &Predicate) -> Option<Linear> {
    match predicate {
        Predicate::Truth(value) => Some(Linear::constant(i128::from(*value))),
        Predicate::Boolean(slot) => path.value(*slot).ok()?.scalar().ok(),
        Predicate::BooleanField { local, offset } => field(path, *local, *offset),
        _ => None,
    }
}

fn atom(path: &Path, predicate: &Predicate) -> Option<Atom> {
    let (relation, left, right) = match predicate {
        Predicate::Compare(relation, left, right) => {
            (*relation, operand(path, left)?, operand(path, right)?)
        }
        Predicate::EqualBool(left, right, equal) => (
            if *equal {
                Comparison::Equal
            } else {
                Comparison::NotEqual
            },
            Operand::Scalar(boolean(path, left)?),
            Operand::Scalar(boolean(path, right)?),
        ),
        _ => (
            Comparison::Equal,
            Operand::Scalar(boolean(path, predicate)?),
            Operand::Scalar(Linear::constant(1)),
        ),
    };
    Some(Atom {
        relation,
        left,
        right,
    })
}

fn guard(
    path: &Path,
    predicate: &Predicate,
    expected: bool,
    into: &mut Vec<Atom>,
    depth: usize,
) -> Option<()> {
    if depth >= GUARD_DEPTH || into.len() >= ATOM_LIMIT {
        return None;
    }
    match predicate {
        Predicate::And(left, right) if expected => {
            guard(path, left, true, into, depth + 1)?;
            guard(path, right, true, into, depth + 1)
        }
        Predicate::Or(left, right) if !expected => {
            guard(path, left, false, into, depth + 1)?;
            guard(path, right, false, into, depth + 1)
        }
        _ => {
            let mut condition = atom(path, predicate)?;
            if !expected {
                condition.relation = complement(condition.relation);
            }
            into.push(condition);
            Some(())
        }
    }
}

fn detach<'a>(
    path: &Path,
    predicate: &'a Predicate,
    conditions: &mut Vec<(&'a Predicate, bool)>,
    output: &mut Vec<Fact>,
) -> Option<()> {
    if conditions.len() > GUARD_DEPTH || output.len() > CLAUSE_LIMIT {
        return None;
    }
    match predicate {
        Predicate::Truth(true) => Some(()),
        Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } => {
            conditions.push((condition, true));
            detach(path, then_predicate, conditions, output)?;
            conditions.pop();
            conditions.push((condition, false));
            detach(path, else_predicate, conditions, output)?;
            conditions.pop();
            Some(())
        }
        Predicate::And(left, right) => {
            detach(path, left, conditions, output)?;
            detach(path, right, conditions, output)
        }
        _ if !conditions.is_empty() => {
            let mut guards = Vec::new();
            for (condition, expected) in conditions.iter() {
                guard(path, condition, *expected, &mut guards, 0)?;
            }
            output.push(Fact {
                conditions: guards,
                consequence: atom(path, predicate)?,
            });
            Some(())
        }
        _ => None,
    }
}

pub(super) fn retain(
    predicate: &Predicate,
    mut path: Path,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Vec<Path>> {
    if let Predicate::And(left, right) = predicate {
        super::tick(remaining)?;
        let mut outcomes = Vec::new();
        for path in retain(left, path, entry, remaining, roots)? {
            outcomes.extend(retain(right, path, entry, remaining, roots)?);
        }
        return limit(outcomes);
    }
    let mut facts = Vec::new();
    if detach(&path, predicate, &mut Vec::new(), &mut facts).is_some() {
        let atoms = facts
            .iter()
            .map(|fact| fact.conditions.len() + 1)
            .sum::<usize>();
        path.deferred_clause_count += facts.len();
        path.deferred_atom_count += atoms;
        if path.deferred_clause_count > CLAUSE_LIMIT || path.deferred_atom_count > ATOM_LIMIT {
            return Err("portable affine call summary exceeds its fact limit".into());
        }
        path.deferred_bytes.extend(facts);
        activate(&mut path)?;
        return Ok(vec![path]);
    }
    retain_true(predicate, path, entry, false, false, remaining, roots)
}

fn current(path: &Path, operand: &Operand) -> Check<Option<Linear>> {
    match operand {
        Operand::Scalar(value) => Ok(Some(value.clone())),
        Operand::Byte(read) => {
            for ((origin, index), value) in &path.reads {
                if read.origin == *origin && same_index(path, &read.index, index)? {
                    return Ok(Some(value.clone()));
                }
            }
            Ok(None)
        }
    }
}

fn same_index(path: &Path, left: &Linear, right: &Linear) -> Check<bool> {
    if left == right {
        return Ok(true);
    }
    let delta = left.clone().sub(right.clone())?;
    Ok(known_inequality(&path.facts, &delta) && known_inequality(&path.facts, &delta.scale(-1)?))
}

fn atom_delta(path: &Path, atom: &Atom) -> Check<Option<Linear>> {
    let (Some(left), Some(right)) = (current(path, &atom.left)?, current(path, &atom.right)?)
    else {
        return Ok(None);
    };
    Ok(Some(left.sub(right)?))
}

fn complement(relation: Comparison) -> Comparison {
    match relation {
        Comparison::Equal => Comparison::NotEqual,
        Comparison::NotEqual => Comparison::Equal,
        Comparison::Less => Comparison::GreaterEqual,
        Comparison::LessEqual => Comparison::Greater,
        Comparison::Greater => Comparison::LessEqual,
        Comparison::GreaterEqual => Comparison::Less,
    }
}

fn holds(path: &Path, delta: &Linear, relation: Comparison) -> Check<bool> {
    let reverse = delta.clone().scale(-1)?;
    let known = |row: &Linear| known_inequality(&path.facts, row);
    match relation {
        Comparison::Equal => Ok(known(delta) && known(&reverse)),
        Comparison::NotEqual => Ok(super::byte_literal_equality(delta)
            .is_some_and(|atom| path.byte_exclusions.contains(&atom))
            || known(&delta.clone().sub(Linear::constant(1))?)
            || known(&reverse.sub(Linear::constant(1))?)),
        Comparison::Less => Ok(known(&reverse.sub(Linear::constant(1))?)),
        Comparison::LessEqual => Ok(known(&reverse)),
        Comparison::Greater => Ok(known(&delta.clone().sub(Linear::constant(1))?)),
        Comparison::GreaterEqual => Ok(known(delta)),
    }
}

fn assume(path: &mut Path, atom: &Atom) -> Check<bool> {
    let Some(delta) = atom_delta(path, atom)? else {
        return Ok(false);
    };
    if holds(path, &delta, atom.relation)? {
        return Ok(true);
    }
    let reverse = delta.clone().scale(-1)?;
    let mut record = |row: Linear| {
        if !path.facts.contains(&row) {
            path.facts.push(row);
        }
    };
    match atom.relation {
        Comparison::Equal => {
            record(delta);
            record(reverse);
        }
        Comparison::Less => record(reverse.sub(Linear::constant(1))?),
        Comparison::LessEqual => record(reverse),
        Comparison::Greater => record(delta.sub(Linear::constant(1))?),
        Comparison::GreaterEqual => record(delta),
        Comparison::NotEqual => {
            if delta.terms.is_empty() {
                record(Linear::constant(-1));
            } else if let Some(key) = super::byte_literal_equality(&delta) {
                if path.byte_exclusions.len() >= CLAUSE_LIMIT {
                    return Ok(false);
                }
                if !path.byte_exclusions.contains(&key) {
                    path.byte_exclusions.push(key);
                }
            } else {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub(super) fn activate(path: &mut Path) -> Check<()> {
    if path.deferred_bytes.is_empty() {
        return Ok(());
    }
    let mut pending = std::mem::take(&mut path.deferred_bytes);
    loop {
        let before = pending.len();
        let mut dormant = Vec::new();
        for fact in pending {
            let mut ready = true;
            for guard in &fact.conditions {
                let established = if let Some(delta) = atom_delta(path, guard)? {
                    holds(path, &delta, guard.relation)?
                } else {
                    false
                };
                if !established {
                    ready = false;
                    break;
                }
            }
            if !ready || !assume(path, &fact.consequence)? {
                dormant.push(fact);
            }
        }
        if dormant.len() == before || dormant.is_empty() {
            path.deferred_bytes = dormant;
            return Ok(());
        }
        pending = dormant;
    }
}

fn atom_touches(atom: &Atom, origin: usize) -> bool {
    [&atom.left, &atom.right]
        .iter()
        .any(|operand| matches!(operand,Operand::Byte(read) if read.origin==origin))
}

pub(super) fn forget(path: &mut Path, origin: usize) {
    path.deferred_bytes.retain(|fact| {
        !atom_touches(&fact.consequence, origin)
            && fact
                .conditions
                .iter()
                .all(|guard| !atom_touches(guard, origin))
    });
}
