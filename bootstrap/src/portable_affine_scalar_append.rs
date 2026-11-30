// Copyright Bret Taylor

//! Apply the verified frame of a pure helper that appends one scalar.
use super::{Check, OUTSIDE, Path, Value, storage};
use crate::{
    ir::{Element, Function, Ty},
    proof::{Comparison, Predicate, ProofStorage, Term},
};

pub(super) struct Append<'a> {
    input: usize,
    value: &'a Term,
    element: Ty,
}

pub(super) fn summary(function: &Function) -> Option<Append<'_>> {
    let effects = crate::proof_budget::storage_effects(&function.body).ok()?;
    if function.host_io
        || !function.calls.is_empty()
        || effects.allocates
        || effects.releases
        || !function.proof.writes.is_empty()
        || function.borrowed_result.is_some()
    {
        return None;
    }
    let Ty::Storage {
        element: element @ Element::Unsigned(16 | 32 | 64),
    } = function.result
    else {
        return None;
    };
    let mut input = None;
    for (slot, &ty) in function.locals[..function.parameters].iter().enumerate() {
        if ty == function.result {
            if input.replace(slot).is_some() {
                return None;
            }
        } else if !matches!(ty, Ty::Unsigned(8 | 16 | 32 | 64)) {
            return None;
        }
    }
    let input = input?;
    let (result, guarantee) = function.proof.ensures.as_ref()?;
    let prior_len = |term: &Term| {
        matches!(term, Term::Old(inner)
        if matches!(inner.as_ref(), Term::Length(slot) if *slot == input))
    };
    let extra_cell = |term: &Term| matches!(term, Term::Constant(1));
    let prior_capacity = |term: &Term| {
        matches!(term, Term::Old(inner)
        if matches!(inner.as_ref(), Term::StorageCapacity(slot) if *slot == input))
    };
    let place = |storage: &ProofStorage, local, old| {
        storage.local == local && storage.offset.is_none() && storage.old == old
    };
    let (mut extent, mut capacity, mut frame, mut value) = (false, false, false, None);
    let mut pending = vec![guarantee];
    while let Some(predicate) = pending.pop() {
        if let Predicate::And(left, right) = predicate {
            pending.extend([left.as_ref(), right.as_ref()]);
            continue;
        }
        match predicate {
            Predicate::Compare(Comparison::Equal, left, right) => {
                for (left, right) in [(left, right), (right, left)] {
                    extent |= matches!(left, Term::Length(slot) if slot == result)
                        && matches!(right, Term::Add(a, b) if prior_len(a) && extra_cell(b) || prior_len(b) && extra_cell(a));
                    capacity |= matches!(left, Term::StorageCapacity(slot) if slot == result)
                        && prior_capacity(right);
                    let appended = matches!(left, Term::Index { local, index, ty }
                        if local == result && *ty == element.ty() && prior_len(index));
                    if appended && valid_word(function, right, element.ty()) {
                        value = Some(right);
                    }
                }
            }
            Predicate::SameElementsRange {
                destination: to,
                source: from,
                start: Term::Constant(0),
                count,
                element: width,
            } => {
                frame |= *width == element
                    && prior_len(count)
                    && (place(to, *result, false) && place(from, input, true)
                        || place(to, input, true) && place(from, *result, false));
            }
            _ => {}
        }
    }
    (extent && capacity && frame).then_some(Append {
        input,
        value: value?,
        element: element.ty(),
    })
}

fn valid_word(function: &Function, value: &Term, element: Ty) -> bool {
    match value {
        Term::Local(slot) => *slot < function.parameters && function.locals[*slot] == element,
        Term::Constant(value) => element
            .integer_range()
            .is_some_and(|(lower, upper)| lower <= *value && *value <= upper),
        _ => false,
    }
}

impl Append<'_> {
    pub(super) fn run(
        &self,
        mut path: Path,
        actuals: &[Value],
        roots: &mut std::collections::BTreeMap<super::Key, super::Judgment>,
    ) -> Check<(Path, Value)> {
        let mut owner = actuals.get(self.input).ok_or(OUTSIDE)?.clone().storage()?;
        if owner.element != self.element {
            return Err(OUTSIDE.into());
        }
        let value = match self.value {
            Term::Local(slot) => actuals.get(*slot).ok_or(OUTSIDE)?.clone().scalar()?,
            Term::Constant(literal) => crate::linear::Linear::constant(*literal),
            _ => return Err(OUTSIDE.into()),
        };
        storage::initialize_cell(&mut path, &mut owner, &value, roots)?;
        Ok((path, Value::Storage(owner)))
    }
}
