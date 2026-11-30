// Copyright Bret Taylor

//! Congruence for checked calls on initialized numeric views.

use crate::ir::{Callee, Element, Program, Ty};

use super::sequence::{RangeKind, SequenceSpan};
use super::{Check, Checker, Linear, RangeEquality, SequencePoint, State, Value, Word};

#[derive(Clone)]
enum ReadonlyArgument {
    Integer(Linear),
    Bytes {
        start: SequencePoint,
        length: Linear,
    },
}

#[derive(Clone)]
pub(super) struct ReadonlyCall {
    callee: usize,
    projection: usize,
    arguments: Vec<ReadonlyArgument>,
}

#[derive(Clone)]
pub(super) struct MutableSequenceCall {
    pub(super) callee: usize,
    pub(super) element: Element,
    pub(super) output: SequencePoint,
    pub(super) entry: SequenceSpan,
    pub(super) input: SequenceSpan,
    scalar: Option<Linear>,
}

fn readonly_local_type(ty: Ty) -> bool {
    matches!(
        ty,
        Ty::Unit
            | Ty::Bool
            | Ty::Unsigned(_)
            | Ty::Signed(_)
            | Ty::Array {
                element: Element::Unsigned(_) | Element::Signed(_),
                ..
            }
            | Ty::Slice {
                element: Element::Unsigned(_) | Element::Signed(_),
                ..
            }
    )
}

pub(super) fn deterministic_local_closure(program: &Program, target: usize) -> bool {
    deterministic_closure(program, target, false)
}

fn deterministic_closure(program: &Program, target: usize, scalar_records: bool) -> bool {
    let local_type = |ty| {
        readonly_local_type(ty)
            || (scalar_records
                && matches!(ty, Ty::Aggregate { id, .. } if program.scalar_value_aggregates.contains(&id)))
    };
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![target];
    while let Some(id) = work.pop() {
        if !seen.insert(id) {
            continue;
        }
        let f = &program.functions[id];
        if f.host_io
            || f.proof.stream_io
            || !f.proof.terminates
            || !f.proof.no_trap
            || !f.locals.iter().copied().all(local_type)
            || !local_type(f.result)
            || !crate::verify_image::block_uses_only_calls(&f.body, |callee| {
                let Callee::Function(child) = callee else {
                    return false;
                };
                let target = &program.functions[child];
                if target.representation_scope != f.representation_scope
                    && !(scalar_records && target.proof.deterministic_bytes)
                {
                    return false;
                }
                work.push(child);
                true
            })
        {
            return false;
        }
    }
    true
}

const IMMUTABLE_BYTES: Ty = Ty::Slice {
    element: Element::Unsigned(8),
    mutable: false,
};

pub(crate) fn deterministic_byte_layout(
    inputs: &[Ty],
    result: Ty,
    scalar_aggregate: impl FnOnce(usize) -> bool,
) -> bool {
    inputs.contains(&IMMUTABLE_BYTES)
        && inputs
            .iter()
            .all(|&ty| ty == IMMUTABLE_BYTES || matches!(ty, Ty::Unsigned(_)))
        && (matches!(result, Ty::Unsigned(_))
            || matches!(result, Ty::Aggregate { id, .. } if scalar_aggregate(id)))
}

pub(super) fn verify_deterministic_byte_contracts(program: &Program) -> Check<()> {
    for id in 0..program.functions.len() {
        verify_deterministic_byte_operation(program, id)?;
    }
    Ok(())
}

pub(crate) fn verify_deterministic_byte_operation(program: &Program, id: usize) -> Check<()> {
    let function = &program.functions[id];
    if !function.proof.deterministic_bytes {
        return Ok(());
    }
    let inputs = &function.locals[..function.parameters];
    if function.representation_scope.is_none()
        || function.proof.stream_io
        || !deterministic_byte_layout(inputs, function.result, |id| {
            program.scalar_value_aggregates.contains(&id)
        })
        || !function.proof.writes.is_empty()
        || !deterministic_closure(program, id, true)
    {
        return Err(format!("{}: deterministic_bytes requires a concrete closed provider with immutable byte inputs and a scalar result layout", function.name).into());
    }
    Ok(())
}

impl Checker<'_> {
    pub(super) fn remember_readonly_call(
        &mut self,
        callee: usize,
        state: &State,
        value: &Value,
    ) -> Check<()> {
        let f = &self.program.functions[callee];
        let params = &f.locals[..f.parameters];
        let exported = f.proof.deterministic_bytes;
        if (!exported
            && (f.representation_scope != self.function.representation_scope
                || !matches!(f.result, Ty::Unsigned(_))))
            || !f.proof.writes.is_empty()
            || !params.contains(&IMMUTABLE_BYTES)
            || !params
                .iter()
                .all(|&ty| ty == IMMUTABLE_BYTES || matches!(ty, Ty::Unsigned(_)))
            || state.ranges.is_empty()
        {
            return Ok(());
        }
        let eligible = *self
            .readonly_callees
            .entry(callee)
            .or_insert_with(|| deterministic_closure(self.program, callee, exported));
        if !eligible {
            return Ok(());
        }
        let mut arguments = Vec::with_capacity(params.len());
        for slot in 0..params.len() {
            match state.local(slot)? {
                Value::Integer(value) => arguments.push(ReadonlyArgument::Integer(value.clone())),
                Value::Sequence(view) => {
                    let Some(start) = state.sequence_point(&view, Linear::constant(0), false)?
                    else {
                        return Ok(());
                    };
                    arguments.push(ReadonlyArgument::Bytes {
                        start,
                        length: view.length.clone(),
                    });
                }
                _ => return Ok(()),
            }
        }
        let mut remember = |result: &Linear, projection| {
            self.readonly_calls.insert(
                result.clone(),
                ReadonlyCall {
                    callee,
                    projection,
                    arguments: arguments.clone(),
                },
            );
        };
        match value {
            Value::Integer(result) => remember(result, 0),
            Value::Aggregate(words) if exported => {
                for (projection, word) in words.iter().enumerate() {
                    if let Word::Integer(result) | Word::Unknown(result, _) = word {
                        remember(result, projection);
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub(super) fn readonly_results_equal(
        &mut self,
        state: &State,
        lhs: &Linear,
        rhs: &Linear,
    ) -> Check<bool> {
        let (Some(lhs), Some(rhs)) = (self.readonly_calls.get(lhs), self.readonly_calls.get(rhs))
        else {
            return Ok(false);
        };
        if lhs.callee != rhs.callee
            || lhs.projection != rhs.projection
            || lhs.arguments.len() != rhs.arguments.len()
        {
            return Ok(false);
        }
        let (lhs, rhs) = (lhs.clone(), rhs.clone());
        for (left, right) in lhs.arguments.iter().zip(&rhs.arguments) {
            let equal = match (left, right) {
                (ReadonlyArgument::Integer(a), ReadonlyArgument::Integer(b)) => {
                    self.equal_index(state, a, b)?
                }
                (
                    ReadonlyArgument::Bytes {
                        start: a,
                        length: a_len,
                    },
                    ReadonlyArgument::Bytes {
                        start: b,
                        length: b_len,
                    },
                ) => {
                    self.equal_index(state, a_len, b_len)?
                        && self.range_holds(
                            state,
                            &RangeEquality::bytes(a.clone(), b.clone(), a_len.clone()),
                        )?
                }
                _ => false,
            };
            if !equal {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl Checker<'_> {
    pub(super) fn remember_mutable_sequence_call(
        &mut self,
        callee: usize,
        state: &State,
    ) -> Check<()> {
        let function = &self.program.functions[callee];
        let [
            Ty::Slice {
                element: element @ Element::Unsigned(_),
                mutable: true,
            },
            Ty::Slice {
                element: Element::Unsigned(8),
                mutable: false,
            },
            scalars @ ..,
        ] = &function.locals[..function.parameters]
        else {
            return Ok(());
        };
        if !matches!(scalars, [] | [Ty::Unsigned(_)]) {
            return Ok(());
        }
        let element = *element;
        if function.representation_scope != self.function.representation_scope
            || function.result != Ty::Unit
            || function.proof.writes != [0]
            || self.mutable_sequence_calls.len() >= 64
            || (state.block_histories.is_empty()
                && !state
                    .ranges
                    .iter()
                    .any(|range| range.kind == RangeKind::PreservedElements(element)))
        {
            return Ok(());
        }
        if !*self
            .readonly_callees
            .entry(callee)
            .or_insert_with(|| deterministic_local_closure(self.program, callee))
        {
            return Ok(());
        }
        let (Value::Sequence(changed), Value::Sequence(input)) = (state.local(0)?, state.local(1)?)
        else {
            return Ok(());
        };
        let zero = Linear::constant(0);
        let (Some(output), Some(entry), Some(input_point)) = (
            state.sequence_point(&changed, zero.clone(), false)?,
            state.sequence_point(&changed, zero.clone(), true)?,
            state.sequence_point(&input, zero, true)?,
        ) else {
            return Ok(());
        };
        if output.version == entry.version {
            return Ok(());
        }
        self.mutable_sequence_calls.insert(
            output.version,
            MutableSequenceCall {
                callee,
                element,
                output,
                entry: SequenceSpan {
                    start: entry,
                    count: changed.length,
                },
                input: SequenceSpan {
                    start: input_point,
                    count: input.length,
                },
                scalar: if scalars.is_empty() {
                    None
                } else {
                    Some(state.local(2)?.integer()?)
                },
            },
        );
        Ok(())
    }

    /// Compare the actual written windows only using equality of both call
    /// sequence inputs at entry and any scalar argument.
    pub(super) fn mutable_sequence_results_equal(
        &mut self,
        state: &State,
        query: &RangeEquality,
    ) -> Check<bool> {
        let RangeKind::PreservedElements(element) = query.kind else {
            return Ok(false);
        };
        let (Some(left), Some(right)) = (
            self.mutable_sequence_calls.get(&query.destination.version),
            self.mutable_sequence_calls.get(&query.source.version),
        ) else {
            return Ok(false);
        };
        if left.callee != right.callee || left.element != element || right.element != element {
            return Ok(false);
        }
        let (left, right) = (left.clone(), right.clone());
        match (&left.scalar, &right.scalar) {
            (None, None) => {}
            (Some(lhs), Some(rhs)) if self.equal_index(state, lhs, rhs)? => {}
            _ => return Ok(false),
        }
        if !self.equal_index(state, &query.destination.index, &left.output.index)?
            || !self.equal_index(state, &query.source.index, &right.output.index)?
            || !self.equal_index(state, &left.entry.count, &right.entry.count)?
            || !self.equal_index(state, &left.input.count, &right.input.count)?
            || !self.cache.search_implication(
                &state.facts,
                &left.entry.count.clone().sub(query.count.clone())?,
            )?
        {
            return Ok(false);
        }
        if !self.pair_frame_holds(
            state,
            left.entry.start,
            right.entry.start,
            left.entry.count,
            element,
        )? {
            return Ok(false);
        }
        self.frame_range_holds(
            state,
            RangeEquality::bytes(left.input.start, right.input.start, left.input.count),
        )
    }
}
