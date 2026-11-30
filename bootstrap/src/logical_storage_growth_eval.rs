// Copyright Bret Taylor

//! Interpret typed allocation outcomes and linear owner transitions.

use super::super::super::{Projection, Root};
use super::{
    Arm, Body, Check, Chunk, Condition, Extent, Judgment, Linear, Owner, ScalarHelpers, Snapshot,
    Step, ValueExpr, spec,
};
use crate::proof::Comparison;
use std::collections::BTreeMap;

#[derive(Clone)]
enum Value {
    Owner(Owner),
    Element(usize),
    Natural(Linear),
    Overflow,
    Rejection { site: usize, count: Linear },
    Variant(usize, Box<Value>),
    Record(Vec<Option<Value>>),
}

impl Value {
    fn storage(&self) -> Check<&Owner> {
        if let Self::Owner(owner) = self {
            Ok(owner)
        } else {
            Err("expected a logical storage owner".into())
        }
    }

    fn natural(self) -> Check<Linear> {
        if let Self::Natural(value) = self {
            Ok(value)
        } else {
            Err("expected a logical storage extent".into())
        }
    }

    fn owns_storage(&self) -> bool {
        match self {
            Self::Owner(_) | Self::Element(_) => true,
            Self::Variant(_, value) => value.owns_storage(),
            Self::Record(values) => values.iter().flatten().any(Self::owns_storage),
            _ => false,
        }
    }
}

#[derive(Clone)]
struct Path {
    values: Vec<Option<Value>>,
    facts: Vec<Linear>,
    rejected: Vec<usize>,
    next_symbol: usize,
}

impl Path {
    fn assume(&mut self, fact: Linear) {
        if !fact.terms.is_empty() && !self.facts.contains(&fact) {
            self.facts.push(fact);
        }
    }

    fn live(&self, local: usize) -> Check<&Value> {
        self.values[local]
            .as_ref()
            .ok_or_else(|| "storage proof references a moved local".into())
    }

    fn take(&mut self, local: usize) -> Check<Value> {
        let value = self.live(local)?;
        if value.owns_storage() {
            self.values[local]
                .take()
                .ok_or_else(|| "missing storage owner".into())
        } else {
            Ok(value.clone())
        }
    }
}

enum Exit {
    Yield(Option<Value>),
    Return(Value),
}
type Paths = Vec<(Path, Exit)>;

struct Checker<'a> {
    entry: Vec<Value>,
    roots: BTreeMap<[u8; 32], Judgment>,
    scalars: Vec<&'a crate::ir::Function>,
    remaining: usize,
}

pub(super) fn execute(
    body: Body,
    locals: usize,
    scalar_helpers: Option<&ScalarHelpers<'_>>,
    push: bool,
    ensures: &spec::Clause,
) -> Check<Vec<Judgment>> {
    let length = Linear::symbol(0);
    let capacity = Linear::symbol(1);
    let max = Linear::constant(i128::from(u64::MAX));
    let mut values = vec![None; locals];
    let vector = Value::Owner(Owner {
        token: 0,
        contents: Snapshot {
            length: length.clone(),
            capacity: capacity.clone(),
            chunks: vec![Chunk::Entry(0)],
        },
    });
    let entry_scalars = 1 + usize::from(scalar_helpers.is_some());
    let mut entry = vec![vector];
    if push {
        entry.push(Value::Element(1));
    }
    let mut facts = vec![
        length.clone(),
        capacity.clone().sub(length)?,
        max.clone().sub(capacity)?,
    ];
    for scalar in 2..2 + entry_scalars {
        let value = Linear::symbol(scalar);
        facts.push(value.clone());
        facts.push(max.clone().sub(value.clone())?);
        entry.push(Value::Natural(value));
    }
    for (slot, value) in entry.iter().cloned().enumerate() {
        values[slot] = Some(value);
    }
    let mut checker = Checker {
        entry,
        roots: BTreeMap::new(),
        scalars: scalar_helpers
            .into_iter()
            .flat_map(|helpers| helpers.values().copied())
            .collect(),
        remaining: 65_536,
    };
    let initial = Path {
        values,
        facts,
        rejected: Vec::new(),
        next_symbol: 2 + entry_scalars,
    };
    for (path, exit) in checker.block(&body, initial)? {
        let value = match exit {
            Exit::Return(value) | Exit::Yield(Some(value)) => value,
            Exit::Yield(None) => return Err("storage body can return without a result".into()),
        };
        if path.values.iter().flatten().any(Value::owns_storage) {
            return Err("storage body can lose an owner on return".into());
        }
        checker.clause(ensures, &path, &value)?;
    }
    Ok(checker.roots.into_values().collect())
}

impl Checker<'_> {
    fn block(&mut self, body: &Body, initial: Path) -> Check<Paths> {
        let mut paths = vec![(initial, Exit::Yield(None))];
        for step in &body.steps {
            let mut next = Vec::new();
            for (path, exit) in paths {
                if matches!(exit, Exit::Return(_)) {
                    next.push((path, exit));
                } else {
                    self.step(step, path, &mut next)?;
                }
                if next.len() > 128 {
                    return Err("portable storage proof exceeds the path limit".into());
                }
            }
            paths = next;
        }
        for (path, exit) in &mut paths {
            if matches!(exit, Exit::Yield(_)) {
                *exit = Exit::Yield(
                    body.tail
                        .as_ref()
                        .map(|expr| self.value(expr, path))
                        .transpose()?,
                );
            }
        }
        Ok(paths)
    }

    fn step(&mut self, step: &Step, mut path: Path, next: &mut Paths) -> Check<()> {
        match step {
            Step::Bind(local, expr) => path.values[local.slot] = Some(self.value(expr, &mut path)?),
            Step::ScalarCall(local, callee, args) => {
                let actuals = args
                    .iter()
                    .map(|arg| self.value(arg, &mut path)?.natural())
                    .collect::<Check<Vec<_>>>()?;
                let callee = self
                    .scalars
                    .get(*callee)
                    .ok_or("missing checked storage scalar helper")?;
                let applied = crate::portable_affine::apply_contract(
                    callee,
                    &actuals,
                    path.facts.clone(),
                    path.next_symbol,
                    &mut self.remaining,
                )?;
                for premise in applied.preconditions {
                    self.record(premise)?;
                }
                for outcome in applied.paths {
                    let mut returned = path.clone();
                    returned.values[local.slot] = Some(Value::Natural(outcome.result));
                    returned.facts = outcome.facts;
                    returned.next_symbol = outcome.next_symbol;
                    next.push((returned, Exit::Yield(None)));
                }
                return Ok(());
            }
            Step::Return(expr) => {
                let value = self.value(expr, &mut path)?;
                next.push((path, Exit::Return(value)));
                return Ok(());
            }
            Step::AssertPrefix(local) => {
                let current = path.live(local.slot)?.storage()?;
                let entry = self.entry[0].storage()?;
                if current.contents.chunks != entry.contents.chunks {
                    return Err("storage assertion changes the entry prefix".into());
                }
                self.equal(
                    &path,
                    current.contents.length.clone(),
                    entry.contents.length.clone(),
                )?;
            }
            Step::Impossible => return self.goal(&path, Linear::constant(-1)),
            Step::If(test, yes, no) => {
                let guard = self.condition(test, &mut path)?;
                if let Some(accepted) = branch(path.clone(), guard.clone())? {
                    next.extend(self.block(yes, accepted)?);
                }
                if let Some(declined) = branch(path, opposite(guard)?)? {
                    next.extend(self.block(no, declined)?);
                }
                return Ok(());
            }
            Step::Allocate {
                capacity,
                output,
                success,
                failure,
            } => {
                let count = self.value(capacity, &mut path)?.natural()?;
                let fresh = Value::Owner(Owner {
                    token: output.slot + 1,
                    contents: Snapshot {
                        length: Linear::constant(0),
                        capacity: count.clone(),
                        chunks: Vec::new(),
                    },
                });
                self.arm(success, path.clone(), fresh, output.slot, next)?;
                // A count of zero succeeds without consulting the host. A
                // failing nonzero request changes no existing owner.
                if let Some(mut path) = branch(path, count.clone().sub(Linear::constant(1))?)? {
                    path.rejected.push(output.slot);
                    let reason = Value::Rejection {
                        site: output.slot,
                        count,
                    };
                    self.arm(failure, path, reason, output.slot, next)?;
                }
                return Ok(());
            }
            Step::Reserve {
                owner,
                extra,
                limit,
                owner_field,
                output,
                success,
                failure,
            } => {
                let Value::Owner(original) = path.take(owner.slot)? else {
                    return Err("reserve requires a live storage owner".into());
                };
                let required = original
                    .contents
                    .length
                    .clone()
                    .add(self.value(extra, &mut path)?.natural()?)?;
                let limit = self.value(limit, &mut path)?.natural()?;
                for (mut path, outcome) in
                    reserve_outcomes(path, original, required, limit, output.slot)?
                {
                    match outcome {
                        Reserve::Success(owner) => {
                            self.arm(success, path, Value::Owner(owner), output.slot, next)?
                        }
                        Reserve::Failure(original, error) => {
                            if matches!(error, Value::Rejection { .. }) {
                                path.rejected.push(output.slot);
                            }
                            let mut fields = vec![None; 2];
                            fields[*owner_field] = Some(Value::Owner(original));
                            fields[1 - *owner_field] = Some(error);
                            self.arm(failure, path, Value::Record(fields), output.slot, next)?;
                        }
                    }
                }
                return Ok(());
            }
            Step::Initialize {
                owner,
                incoming,
                returned,
                success,
                failure,
            } => {
                let Value::Element(element) = path.take(incoming.slot)? else {
                    return Err("initialization requires a live incoming element".into());
                };
                let storage = path.live(owner.slot)?.storage()?;
                let length = storage.contents.length.clone();
                let fits = storage
                    .contents
                    .capacity
                    .clone()
                    .sub(length.clone())?
                    .sub(Linear::constant(1))?;

                let full_guard = opposite(fits.clone())?;
                if !full_guard.terms.is_empty() || full_guard.constant >= 0 {
                    let mut full = path.clone();
                    full.assume(full_guard);
                    full.values[returned.slot] = Some(Value::Element(element));
                    self.return_arm(failure, full, next)?;
                }

                if let Some(mut ready) = branch(path, fits)? {
                    let mut updated = ready.live(owner.slot)?.storage()?.clone();
                    updated.contents.chunks.push(Chunk::Element {
                        occurrence: element,
                        position: length.clone(),
                    });
                    updated.contents.length = length.add(Linear::constant(1))?;
                    ready.values[owner.slot] = Some(Value::Owner(updated));
                    self.return_arm(success, ready, next)?;
                }
                return Ok(());
            }
        }
        next.push((path, Exit::Yield(None)));
        Ok(())
    }

    fn arm(
        &mut self,
        arm: &Arm,
        mut path: Path,
        payload: Value,
        output: usize,
        next: &mut Paths,
    ) -> Check<()> {
        path.values[arm.payload.slot] = Some(payload);
        for (mut path, exit) in self.block(&arm.body, path)? {
            match exit {
                Exit::Return(_) => next.push((path, exit)),
                Exit::Yield(Some(value)) => {
                    path.values[output] = Some(value);
                    next.push((path, Exit::Yield(None)));
                }
                Exit::Yield(None) => {
                    return Err("storage result arm does not yield an owner".into());
                }
            }
        }
        Ok(())
    }

    fn value(&mut self, expr: &ValueExpr, path: &mut Path) -> Check<Value> {
        Ok(match expr {
            ValueExpr::Local(local) => path.take(local.slot)?,
            ValueExpr::Field(local, ordinal) => {
                let Some(Value::Record(fields)) = path.values[local.slot].as_mut() else {
                    return Err("storage proof expects a live record".into());
                };
                let field = fields
                    .get_mut(*ordinal)
                    .ok_or("storage proof field is unavailable")?;
                let value = field.as_ref().ok_or("storage proof moves a field twice")?;
                if value.owns_storage() {
                    field.take().ok_or("storage proof moves a field twice")?
                } else {
                    value.clone()
                }
            }
            ValueExpr::Number(value) => Value::Natural(Linear::constant(i128::from(*value))),
            ValueExpr::Overflow => Value::Overflow,
            ValueExpr::Arithmetic(operation, lhs, rhs) => {
                let lhs = self.value(lhs, path)?.natural()?;
                let rhs = self.value(rhs, path)?.natural()?;
                let value = if *operation == crate::syntax::Op::Add {
                    lhs.add(rhs)?
                } else {
                    lhs.sub(rhs)?
                };
                let needed = if *operation == crate::syntax::Op::Subtract {
                    value.clone()
                } else {
                    Linear::constant(i128::from(u64::MAX)).sub(value.clone())?
                };
                self.goal(path, needed)?;
                Value::Natural(value)
            }
            ValueExpr::Extent(local, kind) => {
                let owner = path.live(local.slot)?.storage()?;
                Value::Natural(match kind {
                    Extent::Length => owner.contents.length.clone(),
                    Extent::Capacity => owner.contents.capacity.clone(),
                })
            }
            ValueExpr::Record(fields) => {
                let mut record = vec![None; fields.len()];
                for (ordinal, expr) in fields {
                    record[*ordinal] = Some(self.value(expr, path)?);
                }
                Value::Record(record)
            }
            ValueExpr::Variant(tag, expr) => {
                Value::Variant(*tag, Box::new(self.value(expr, path)?))
            }
            ValueExpr::Move {
                source,
                destination,
            } => {
                let Value::Owner(source) = path.take(source.slot)? else {
                    return Err("expected source owner".into());
                };
                let Value::Owner(mut destination) = path.take(destination.slot)? else {
                    return Err("expected destination owner".into());
                };
                if source.token == destination.token {
                    return Err("storage move aliases the destination".into());
                }
                self.goal(path, destination.contents.length.clone().scale(-1)?)?;
                self.goal(
                    path,
                    destination
                        .contents
                        .capacity
                        .clone()
                        .sub(source.contents.length.clone())?,
                )?;
                destination.contents.length = source.contents.length;
                destination.contents.chunks = source.contents.chunks;
                Value::Owner(destination)
            }
        })
    }

    fn return_arm(&mut self, arm: &Body, initial: Path, next: &mut Paths) -> Check<()> {
        for (path, exit) in self.block(arm, initial)? {
            let returned = match exit {
                Exit::Return(value) | Exit::Yield(Some(value)) => value,
                Exit::Yield(None) => return Err("initialization arm needs a result".into()),
            };
            next.push((path, Exit::Return(returned)));
        }
        Ok(())
    }

    fn condition(&mut self, condition: &Condition, path: &mut Path) -> Check<Linear> {
        let lhs = self.value(&condition.lhs, path)?.natural()?;
        let rhs = self.value(&condition.rhs, path)?.natural()?;
        guard_row(condition.op, lhs, rhs)
    }

    fn place<'a>(
        &'a self,
        place: &spec::LogicalPlace,
        path: &'a Path,
        result: &'a Value,
    ) -> Check<&'a Value> {
        let mut found = match place.place.root {
            Root::Parameter(id) if place.at_entry => &self.entry[id],
            Root::Parameter(id) => path.live(id)?,
            Root::Result if !place.at_entry => result,
            _ => return Err("unsupported storage proof place".into()),
        };
        for field in &place.place.projections {
            found = match (field, found) {
                (Projection::Field(ordinal), Value::Record(fields)) => fields
                    .get(*ordinal)
                    .and_then(Option::as_ref)
                    .ok_or("storage proof field is unavailable")?,
                (Projection::Payload { tag, index: 0 }, Value::Variant(actual, value))
                    if tag == actual =>
                {
                    value
                }
                _ => return Err("storage proof uses an inactive payload".into()),
            };
        }
        Ok(found)
    }

    fn number(&self, expr: &spec::Number, path: &Path, result: &Value) -> Check<Linear> {
        match expr {
            spec::Number::Literal(value) => Ok(Linear::constant(i128::from(*value))),
            spec::Number::Scalar(place) => self.place(place, path, result)?.clone().natural(),
            spec::Number::Length(place) => Ok(self
                .place(place, path, result)?
                .storage()?
                .contents
                .length
                .clone()),
            spec::Number::Capacity(place) => Ok(self
                .place(place, path, result)?
                .storage()?
                .contents
                .capacity
                .clone()),
            spec::Number::Add(lhs, rhs) => self
                .number(lhs, path, result)?
                .add(self.number(rhs, path, result)?),
            spec::Number::Scale(factor, value) => {
                self.number(value, path, result)?.scale(i128::from(*factor))
            }
        }
    }

    fn proof_guard(
        &self,
        guard: &spec::Guard,
        path: Path,
        result: &Value,
    ) -> Check<Vec<(Path, bool)>> {
        match guard {
            spec::Guard::Compare(compare) => {
                let lhs = self.number(&compare.lhs, &path, result)?;
                let rhs = self.number(&compare.rhs, &path, result)?;
                let test = guard_row(compare.op, lhs, rhs)?;
                let yes = branch(path.clone(), test.clone())?.map(|next| (next, true));
                let no = branch(path, opposite(test)?)?.map(|next| (next, false));
                Ok(yes.into_iter().chain(no).collect())
            }
            spec::Guard::Or(first, second) => {
                let mut paths = Vec::new();
                for (path, truth) in self.proof_guard(first, path, result)? {
                    if truth {
                        paths.push((path, true));
                    } else {
                        paths.extend(self.proof_guard(second, path, result)?);
                    }
                }
                if paths.len() > 128 {
                    return Err("portable storage proof exceeds the path limit".into());
                }
                Ok(paths)
            }
        }
    }

    fn clause(&mut self, clause: &spec::Clause, path: &Path, result: &Value) -> Check<()> {
        match clause {
            spec::Clause::Truth(truth) => {
                if *truth {
                    Ok(())
                } else {
                    self.goal(path, Linear::constant(-1))
                }
            }
            spec::Clause::Disjunction(test) => {
                for (path, truth) in self.proof_guard(test, path.clone(), result)? {
                    if !truth {
                        self.goal(&path, Linear::constant(-1))?;
                    }
                }
                Ok(())
            }
            spec::Clause::And(lhs, rhs) => {
                self.clause(lhs, path, result)?;
                self.clause(rhs, path, result)
            }
            spec::Clause::Compare(compare) => {
                let lhs = self.number(&compare.lhs, path, result)?;
                let rhs = self.number(&compare.rhs, path, result)?;
                if compare.op == Comparison::Equal {
                    return self.equal(path, lhs, rhs);
                }
                self.goal(path, guard_row(compare.op, lhs, rhs)?)
            }
            spec::Clause::If(compare, yes, no) => {
                for (path, truth) in self.proof_guard(compare, path.clone(), result)? {
                    self.clause(if truth { yes } else { no }, &path, result)?;
                }
                Ok(())
            }
            spec::Clause::Match(place, alternatives) => {
                let tag = match self.place(place, path, result)? {
                    Value::Variant(tag, _) => *tag,
                    Value::Overflow => 0,
                    _ => return Err("expected a known logical result tag".into()),
                };
                self.clause(&alternatives[tag], path, result)
            }
            spec::Clause::SameElements(lhs, rhs) => {
                let lhs = self.place(lhs, path, result)?.storage()?;
                let rhs = self.place(rhs, path, result)?.storage()?;
                if lhs.contents.chunks != rhs.contents.chunks {
                    return Err("storage body changes the initialized sequence".into());
                }
                self.equal(
                    path,
                    lhs.contents.length.clone(),
                    rhs.contents.length.clone(),
                )
            }
            spec::Clause::SameAllocation(lhs, rhs) => {
                let lhs = self.place(lhs, path, result)?.storage()?;
                let rhs = self.place(rhs, path, result)?.storage()?;
                if lhs.token != rhs.token {
                    return Err("storage body returns a different allocation".into());
                }
                Ok(())
            }
            spec::Clause::SameElement(lhs, rhs) => {
                match (
                    self.place(lhs, path, result)?,
                    self.place(rhs, path, result)?,
                ) {
                    (Value::Element(left), Value::Element(right)) if left == right => Ok(()),
                    _ => Err("storage body changes the incoming element".into()),
                }
            }
            spec::Clause::Prefix {
                current,
                saved,
                start,
                count,
            } => {
                let current = self.place(current, path, result)?.storage()?;
                let saved = self.place(saved, path, result)?.storage()?;
                if !current.contents.chunks.starts_with(&saved.contents.chunks) {
                    return Err("storage body changes the required prefix".into());
                }
                let length = saved.contents.length.clone();
                let extent = current.contents.length.clone();
                self.equal(path, self.number(start, path, result)?, Linear::constant(0))?;
                self.equal(path, self.number(count, path, result)?, length.clone())?;
                self.goal(path, extent.sub(length)?)
            }
            spec::Clause::Stored {
                owner,
                index,
                element,
            } => {
                let owner = self.place(owner, path, result)?.storage()?;
                let Value::Element(occurrence) = self.place(element, path, result)? else {
                    return Err("stored element must be a formal owner".into());
                };
                let position = owner
                    .contents
                    .chunks
                    .iter()
                    .find_map(|chunk| {
                        if let Chunk::Element {
                            occurrence: actual,
                            position,
                        } = chunk
                            && actual == occurrence
                        {
                            Some(position.clone())
                        } else {
                            None
                        }
                    })
                    .ok_or("storage result does not contain the original element")?;
                self.equal(path, position, self.number(index, path, result)?)
            }
            spec::Clause::Rejected { error, count } => {
                let Value::Rejection {
                    site,
                    count: actual,
                } = self.place(error, path, result)?
                else {
                    return Err("storage body did not return the observed allocation error".into());
                };
                if !path.rejected.contains(site) {
                    return Err("allocation rejection has no matching call".into());
                }
                let expected = self.number(count, path, result)?;
                self.equal(path, actual.clone(), expected)
            }
        }
    }

    fn equal(&mut self, path: &Path, lhs: Linear, rhs: Linear) -> Check<()> {
        let delta = lhs.sub(rhs)?;
        self.goal(path, delta.clone())?;
        self.goal(path, delta.scale(-1)?)
    }

    fn goal(&mut self, path: &Path, inequality: Linear) -> Check<()> {
        if inequality.terms.is_empty() && inequality.constant >= 0
            || path.facts.contains(&inequality)
            || crate::portable_affine::covers_difference_chain(
                &path.facts,
                &inequality.clone().normalized(),
            )
        {
            return Ok(());
        }
        self.record(Judgment::from_affine(&path.facts, &inequality)?)
    }

    fn record(&mut self, root: Judgment) -> Check<()> {
        self.roots.entry(root.key).or_insert(root);
        if self.roots.len() > 64 {
            return Err("portable storage proof exceeds the affine root limit".into());
        }
        Ok(())
    }
}

fn guard_row(op: Comparison, lhs: Linear, rhs: Linear) -> Check<Linear> {
    match op {
        Comparison::Less => rhs.sub(lhs)?.sub(Linear::constant(1)),
        Comparison::LessEqual => rhs.sub(lhs),
        Comparison::Greater => lhs.sub(rhs)?.sub(Linear::constant(1)),
        Comparison::GreaterEqual => lhs.sub(rhs),
        _ => Err("storage proof branching needs an ordered comparison".into()),
    }
}

fn opposite(guard: Linear) -> Check<Linear> {
    Linear::constant(-1).sub(guard)
}

fn branch(mut path: Path, test: Linear) -> Check<Option<Path>> {
    if test.terms.is_empty() && test.constant < 0 || path.facts.contains(&opposite(test.clone())?) {
        return Ok(None);
    }
    path.assume(test);
    Ok(Some(path))
}

enum Reserve {
    Success(Owner),
    Failure(Owner, Value),
}

// This projection is admitted only for the normalized checked Reserve
// statement. It instantiates its negotiated capacity and owner/failure
// frame, without rechecking the callee's implementation or witnesses.
fn reserve_outcomes(
    path: Path,
    original: Owner,
    required: Linear,
    limit: Linear,
    site: usize,
) -> Check<Vec<(Path, Reserve)>> {
    let mut outcomes = Vec::new();
    let cap = original.contents.capacity.clone();
    let one = Linear::constant(1);
    let (within_cap, outside_cap) = fork(path, limit.clone().sub(cap.clone())?)?;
    if let Some(path) = outside_cap {
        outcomes.push((path, Reserve::Failure(original.clone(), Value::Overflow)));
    }
    let Some(within_cap) = within_cap else {
        return Ok(outcomes);
    };
    let (within_limit, outside_limit) = fork(within_cap, limit.clone().sub(required.clone())?)?;
    if let Some(mut path) = outside_limit {
        // Under the first complement the checked Error disjunction
        // specializes to the required count exceeding the old capacity.
        path.assume(required.clone().sub(cap.clone())?.sub(one.clone())?);
        outcomes.push((path, Reserve::Failure(original.clone(), Value::Overflow)));
    }
    let Some(within_limit) = within_limit else {
        return Ok(outcomes);
    };
    let (unchanged, growing) = fork(within_limit, cap.clone().sub(required.clone())?)?;
    if let Some(path) = unchanged {
        outcomes.push((path, Reserve::Success(original.clone())));
    }
    let Some(growing) = growing else {
        return Ok(outcomes);
    };
    let doubled = cap.clone().scale(2)?;
    let (limited, below_limit) = fork(growing, doubled.clone().sub(limit.clone())?)?;
    let mut cases = Vec::new();
    if let Some(path) = limited {
        cases.push((path, limit.clone()));
    }
    if let Some(path) = below_limit {
        let (doubled_case, exact) = fork(path, doubled.clone().sub(required.clone())?)?;
        if let Some(path) = doubled_case {
            cases.push((path, doubled));
        }
        if let Some(path) = exact {
            cases.push((path, required.clone()));
        }
    }
    for (path, count) in cases {
        outcomes.push((
            path.clone(),
            Reserve::Failure(
                original.clone(),
                Value::Rejection {
                    site,
                    count: count.clone(),
                },
            ),
        ));
        let mut successful = path;
        successful.assume(count.clone().sub(required.clone())?);
        successful.assume(count.clone().sub(cap.clone())?);
        successful.assume(limit.clone().sub(count.clone())?);
        let mut owner = original.clone();
        // Growth leaves the result's identity relative to the entry owner
        // unspecified. This fresh symbolic identity tracks its later moves.
        owner.token = site + 1;
        owner.contents.capacity = count;
        outcomes.push((successful, Reserve::Success(owner)));
    }
    Ok(outcomes)
}

fn fork(path: Path, test: Linear) -> Check<(Option<Path>, Option<Path>)> {
    Ok((
        branch(path.clone(), test.clone())?,
        branch(path, opposite(test)?)?,
    ))
}
