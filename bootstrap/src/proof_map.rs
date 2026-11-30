// Copyright Bret Taylor

//! Functional range summaries for checked pointwise scalar operations.

use super::{
    Check, Checker, ProofStorage, State, Term,
    sequence::{RangeEquality, RangeKind},
};
use crate::{
    ir::{Element, Function},
    linear::Linear,
};

#[derive(Debug)]
pub(crate) struct MapSpec {
    pub destination: ProofStorage,
    pub source: ProofStorage,
    pub start: Term,
    pub count: Term,
    pub function: usize,
    pub arguments: Vec<Term>,
    pub element: Element,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct MapOperation {
    function: usize,
    args: Vec<Linear>,
}

pub(super) struct ScalarCall {
    pub(super) function: usize,
    pub(super) args: Vec<Linear>,
}

pub(super) fn scalar_operation(function: &Function) -> bool {
    function.proof.no_trap
        && function.proof.terminates
        && function.proof.requires.is_empty()
        && function.reads.is_empty()
        && function.proof.writes.is_empty()
        && !function.host_io
        && function.representation_scope.is_none()
        && function.parameters > 0
        && function.result.integer_bits().is_some()
        && function.locals[..function.parameters]
            .iter()
            .all(|ty| *ty == function.result)
}

impl Checker<'_> {
    pub(super) fn apply_mapped_elements(
        &mut self,
        mut state: State,
        spec: &MapSpec,
        assume: bool,
    ) -> Check<Vec<State>> {
        if assume && !self.function.proof.uses_mapped_elements {
            return Ok(vec![state]);
        }
        let function = self
            .program
            .functions
            .get(spec.function)
            .ok_or("invalid mapped function")?;
        if !scalar_operation(function)
            || function.result != spec.element.ty()
            || function.parameters != spec.arguments.len() + 1
        {
            return Err("mapped_elements requires a total effect-free scalar function".into());
        }
        let args = spec
            .arguments
            .iter()
            .map(|arg| self.proof_term(&mut state, arg, false))
            .collect::<Check<Vec<_>>>()?;
        let (minimum, maximum) = function
            .result
            .integer_range()
            .ok_or("mapped function requires integers")?;
        for arg in &args {
            self.prove_nonnegative(
                &state,
                &arg.clone().sub(Linear::constant(minimum))?,
                "mapped_elements scalar argument may be out of range",
            )?;
            self.prove_nonnegative(
                &state,
                &Linear::constant(maximum).sub(arg.clone())?,
                "mapped_elements scalar argument may be out of range",
            )?;
        }
        let operation = MapOperation {
            function: spec.function,
            args,
        };
        let id = self
            .map_operations
            .iter()
            .position(|known| *known == operation)
            .unwrap_or_else(|| {
                self.map_operations.push(operation);
                self.map_operations.len() - 1
            });
        let mut range = self.storage_range(
            &mut state,
            spec.destination,
            spec.source,
            &spec.start,
            &spec.count,
            spec.element,
        )?;
        if let Some(range) = &mut range.equality {
            range.kind = RangeKind::MappedElements(id);
        }
        if assume {
            return self.apply_sequence_range(state, range.equality, range.bounds, true);
        }
        for (bound, diagnostic) in &range.bounds {
            self.prove_nonnegative(&state, bound, diagnostic)?;
        }
        if let Some(range) = range.equality
            && self.mapped_range_holds(&mut state, &range, id, spec.element)?
        {
            Ok(Vec::new())
        } else {
            Ok(vec![state])
        }
    }

    fn mapped_range_holds(
        &mut self,
        state: &mut State,
        goal: &RangeEquality,
        id: usize,
        element: Element,
    ) -> Check<bool> {
        let zero = Linear::constant(0);
        let one = Linear::constant(1);
        if self.equal_index(state, &goal.count, &zero)? {
            return Ok(true);
        }
        let operation = self.map_operations[id].clone();
        let known: Vec<_> = state
            .ranges
            .iter()
            .filter(|range| matches!(range.kind, RangeKind::MappedElements(_)))
            .cloned()
            .collect();
        for range in &known {
            let Some(prefix) = self.map_prefix(state, goal, range, &operation, element)? else {
                continue;
            };
            if self
                .cache
                .search_implication(&state.facts, &prefix.clone().sub(goal.count.clone())?)?
            {
                return Ok(true);
            }
            let remaining = goal.count.clone().sub(prefix.clone())?;
            if !self.cache.search_implication(&state.facts, &remaining)? {
                continue;
            }
            let suffix = RangeEquality {
                kind: goal.kind,
                destination: goal.destination.advance(&prefix)?,
                source: goal.source.advance(&prefix)?,
                count: remaining,
            };
            if self.equal_index(state, &suffix.count, &one)?
                && self.mapped_point_holds(state, &suffix, &operation, element)?
            {
                return Ok(true);
            }
            for candidate in &known {
                if let Some(covered) =
                    self.map_prefix(state, &suffix, candidate, &operation, element)?
                    && self
                        .cache
                        .search_implication(&state.facts, &covered.sub(suffix.count.clone())?)?
                {
                    return Ok(true);
                }
            }
        }
        Ok(self.equal_index(state, &goal.count, &one)?
            && self.mapped_point_holds(state, goal, &operation, element)?)
    }

    fn map_prefix(
        &mut self,
        state: &State,
        goal: &RangeEquality,
        known: &RangeEquality,
        operation: &MapOperation,
        element: Element,
    ) -> Check<Option<Linear>> {
        self.step()?;
        let RangeKind::MappedElements(id) = known.kind else {
            return Ok(None);
        };
        if known.destination.version != goal.destination.version {
            return Ok(None);
        }
        let previous = self.map_operations[id].clone();
        if previous.function != operation.function
            || !self.equal_map_args(state, &previous.args, &operation.args)?
        {
            return Ok(None);
        }
        let shift = goal
            .destination
            .index
            .clone()
            .sub(known.destination.index.clone())?;
        let source = known.source.advance(&shift)?;
        let prefix = known.count.clone().sub(shift.clone())?;
        if !self.cache.search_implication(&state.facts, &shift)?
            || !self.cache.search_implication(&state.facts, &prefix)?
            || !self.equal_index(state, &source.index, &goal.source.index)?
        {
            return Ok(None);
        }
        if source.version != goal.source.version
            && !self.pair_frame_holds(
                state,
                source,
                goal.source.clone(),
                prefix.clone(),
                element,
            )?
        {
            return Ok(None);
        }
        Ok(Some(prefix))
    }

    fn mapped_point_holds(
        &mut self,
        state: &mut State,
        range: &RangeEquality,
        operation: &MapOperation,
        element: Element,
    ) -> Check<bool> {
        let Some(value) = self.observed_storage_point(state, &range.destination, element.ty())?
        else {
            return Ok(false);
        };
        let Some(call) = self.scalar_calls.get(&value) else {
            return Ok(false);
        };
        if call.function != operation.function || call.args.len() != operation.args.len() + 1 {
            return Ok(false);
        }
        let args = call.args.clone();
        let source = self.read_versioned_point(state, range.source.clone(), element.ty())?;
        Ok(self.equal_index(state, &args[0], &source)?
            && self.equal_map_args(state, &args[1..], &operation.args)?)
    }

    fn equal_map_args(&mut self, state: &State, left: &[Linear], right: &[Linear]) -> Check<bool> {
        if left.len() != right.len() {
            return Ok(false);
        }
        for (left, right) in left.iter().zip(right) {
            if !self.equal_index(state, left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
