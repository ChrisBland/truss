// Copyright Bret Taylor

//! Execute the typed storage rules over an arbitrary admitted element type.
//! Allocation identities and initialized sequences are independent of layout.

use super::{Body, Boolean, Check, Clause, Extent, Instruction, Number, StoragePlace};
use crate::{linear::Linear, portable_affine::Judgment, proof::Comparison};
use std::collections::BTreeMap;

const MAX_PATHS: usize = 128;
const MAX_ROOTS: usize = 64;

/// An ordered list of opaque chunks. Each chunk is the full initialized
/// prefix of one entry parameter, including its owned element identities.
#[derive(Clone)]
pub(super) struct Snapshot {
    pub(super) length: Linear,
    pub(super) capacity: Linear,
    pub(super) chunks: Vec<Chunk>,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Chunk {
    Entry(usize),
    Element { occurrence: usize, position: Linear },
}

#[derive(Clone)]
pub(super) struct Owner {
    pub(super) token: usize,
    pub(super) contents: Snapshot,
}

#[derive(Clone)]
enum Value {
    Owner(Owner),
    Boolean(bool),
}

#[derive(Clone)]
struct Path {
    locals: Vec<Option<Value>>,
    facts: Vec<Linear>,
}

impl Path {
    fn owner(&self, local: usize) -> Check<&Owner> {
        match &self.locals[local] {
            Some(Value::Owner(owner)) => Ok(owner),
            _ => Err("storage proof uses an unavailable owner".into()),
        }
    }

    fn take_owner(&mut self, local: usize) -> Check<Owner> {
        match self.locals[local].take() {
            Some(Value::Owner(owner)) => Ok(owner),
            _ => Err("storage proof moves an unavailable owner".into()),
        }
    }

    fn boolean(&self, value: Boolean) -> Check<bool> {
        match value {
            Boolean::Literal(value) => Ok(value),
            Boolean::Local(local) => match &self.locals[local] {
                Some(Value::Boolean(value)) => Ok(*value),
                _ => Err("storage proof uses an unavailable Boolean".into()),
            },
        }
    }

    fn assume(&mut self, fact: Linear) {
        self.facts.push(fact);
    }

    fn proves_directly(&self, goal: &Linear) -> bool {
        goal.terms.is_empty() && goal.constant >= 0 || self.facts.contains(goal)
    }
}

pub(super) fn check(body: Body) -> Check<Vec<Judgment>> {
    let mut path = Path {
        locals: vec![None; body.locals],
        facts: Vec::new(),
    };
    let mut entry = Vec::with_capacity(body.owners);
    for token in 0..body.owners {
        let length = Linear::symbol(2 * token);
        let capacity = Linear::symbol(2 * token + 1);
        path.assume(length.clone());
        path.assume(capacity.clone().sub(length.clone())?);
        path.assume(Linear::constant(i128::from(u64::MAX)).sub(capacity.clone())?);
        let snapshot = Snapshot {
            length,
            capacity,
            chunks: vec![Chunk::Entry(token)],
        };
        path.locals[token] = Some(Value::Owner(Owner {
            token,
            contents: snapshot.clone(),
        }));
        entry.push(snapshot);
    }
    let mut checker = Checker {
        entry: &entry,
        roots: BTreeMap::new(),
    };
    for clause in &body.requires {
        let Clause::Compare(test, lhs, rhs) = clause else {
            return Err("portable storage entry premises must be numeric".into());
        };
        let left = checker.number(lhs, &path, None)?;
        let right = checker.number(rhs, &path, None)?;
        path.facts.extend(inequalities(*test, left, right)?);
    }
    let mut paths = vec![path];
    for instruction in &body.instructions {
        let mut next = Vec::new();
        for path in paths {
            checker.step(instruction, path, &mut next)?;
            if next.len() > MAX_PATHS {
                return Err("portable storage proof exceeds the path limit".into());
            }
        }
        paths = next;
    }
    for mut path in paths {
        let result = path.take_owner(body.result)?;
        if result.token != body.destination {
            return Err("storage move returns a different allocation".into());
        }
        if path
            .locals
            .iter()
            .any(|value| matches!(value, Some(Value::Owner(_))))
        {
            return Err("storage proof loses an owner on return".into());
        }
        for clause in &body.ensures {
            checker.postcondition(clause, &path, &result.contents)?;
        }
    }
    Ok(checker.roots.into_values().collect())
}

struct Checker<'entry> {
    entry: &'entry [Snapshot],
    roots: BTreeMap<[u8; 32], Judgment>,
}

impl Checker<'_> {
    fn step(
        &mut self,
        instruction: &Instruction,
        mut path: Path,
        next: &mut Vec<Path>,
    ) -> Check<()> {
        match *instruction {
            Instruction::Move { from, to } => {
                let owner = path.take_owner(from)?;
                path.locals[to] = Some(Value::Owner(owner));
            }
            Instruction::SetBoolean { to, value } => {
                path.locals[to] = Some(Value::Boolean(path.boolean(value)?));
            }
            Instruction::Transfer { from, to, result } => {
                let input = path.owner(from)?;
                let output = path.owner(to)?;
                if input.token == output.token {
                    return Err("transfer requires distinct storage allocations".into());
                }
                let total = output
                    .contents
                    .length
                    .clone()
                    .add(input.contents.length.clone())?;
                let fits = output.contents.capacity.clone().sub(total.clone())?;

                // A failed transfer retains both owners and leaves their
                // contents and capacities unchanged.
                let mut declined = path.clone();
                declined.assume(Linear::constant(-1).sub(fits.clone())?);
                declined.locals[result] = Some(Value::Boolean(false));
                next.push(declined);

                let mut input = path.take_owner(from)?;
                let mut output = path.take_owner(to)?;
                output.contents.chunks.append(&mut input.contents.chunks);
                input.contents.length = Linear::constant(0);
                output.contents.length = total;
                path.locals[from] = Some(Value::Owner(input));
                path.locals[to] = Some(Value::Owner(output));
                path.locals[result] = Some(Value::Boolean(true));
                path.assume(fits);
            }
            Instruction::Assert(condition) => {
                if !path.boolean(condition)? {
                    return self.goal(&path, Linear::constant(-1));
                }
            }
            Instruction::Release(local) => {
                let owner = path.take_owner(local)?;
                if !path.proves_directly(&owner.contents.length.scale(-1)?) {
                    return Err("storage release requires the transferred owner to be empty".into());
                }
            }
        }
        next.push(path);
        Ok(())
    }

    fn place<'a>(
        &'a self,
        place: StoragePlace,
        path: &'a Path,
        result: Option<&'a Snapshot>,
    ) -> Check<&'a Snapshot> {
        match place {
            StoragePlace::Live(local) => Ok(&path.owner(local)?.contents),
            StoragePlace::Entry(argument) => Ok(&self.entry[argument]),
            StoragePlace::Result => result.ok_or_else(|| "storage result is unavailable".into()),
        }
    }

    fn number(&self, value: &Number, path: &Path, result: Option<&Snapshot>) -> Check<Linear> {
        Ok(match value {
            Number::Constant(value) => Linear::constant(i128::from(*value)),
            Number::Extent(place, kind) => {
                let owner = self.place(*place, path, result)?;
                match kind {
                    Extent::Length => owner.length.clone(),
                    Extent::Capacity => owner.capacity.clone(),
                }
            }
        })
    }

    fn chunks<'a>(&self, snapshot: &'a Snapshot, path: &Path) -> Check<Vec<&'a Chunk>> {
        let mut nonempty = Vec::new();
        for chunk in &snapshot.chunks {
            let empty = match chunk {
                Chunk::Entry(token) => {
                    path.proves_directly(&self.entry[*token].length.clone().scale(-1)?)
                }
                Chunk::Element { .. } => false,
            };
            if !empty {
                nonempty.push(chunk);
            }
        }
        Ok(nonempty)
    }

    fn postcondition(&mut self, clause: &Clause, path: &Path, result: &Snapshot) -> Check<()> {
        match clause {
            Clause::Compare(test, lhs, rhs) => {
                let left = self.number(lhs, path, Some(result))?;
                let right = self.number(rhs, path, Some(result))?;
                for goal in inequalities(*test, left, right)? {
                    self.goal(path, goal)?;
                }
            }
            Clause::SameElements(lhs, rhs) => {
                let left = self.place(*lhs, path, Some(result))?;
                let right = self.place(*rhs, path, Some(result))?;
                if self.chunks(left, path)? != self.chunks(right, path)? {
                    return Err(
                        "storage proof does not preserve the initialized element sequence".into(),
                    );
                }
            }
        }
        Ok(())
    }

    fn goal(&mut self, path: &Path, goal: Linear) -> Check<()> {
        if !path.proves_directly(&goal) {
            let judgment = Judgment::from_affine(&path.facts, &goal)?;
            self.roots.entry(judgment.key).or_insert(judgment);
            if self.roots.len() > MAX_ROOTS {
                return Err("portable storage proof exceeds the affine root limit".into());
            }
        }
        Ok(())
    }
}

fn inequalities(test: Comparison, left: Linear, right: Linear) -> Check<Vec<Linear>> {
    let delta = match test {
        Comparison::Less | Comparison::LessEqual => right.sub(left)?,
        _ => left.sub(right)?,
    };
    Ok(match test {
        Comparison::Equal => vec![delta.clone(), delta.scale(-1)?],
        Comparison::Less | Comparison::Greater => vec![delta.sub(Linear::constant(1))?],
        Comparison::LessEqual | Comparison::GreaterEqual => vec![delta],
        Comparison::NotEqual => return Err("non-convex storage proof comparison".into()),
    })
}
