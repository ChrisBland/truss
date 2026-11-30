// Copyright Bret Taylor

//! Total, proof-only ranked model functions and their scoped equations.

use std::sync::Arc;

use super::super::{RangeEquality, SequencePoint, Value};
use super::{
    Check, Checker, Comparison, Linear, LogicalArgument, LogicalBody, LogicalSequence, LogicalTerm,
    Predicate, Prop, SourceBody, SourceTerm, State, Ty, path_limit,
};

#[path = "proof_compat_fingerprint.rs"]
mod compatibility;
pub(in crate::proof) use compatibility::fnv_window_call;
pub(crate) use compatibility::historical_fingerprint_model;

#[derive(Debug)]
pub enum RankedExpression {
    Term(SourceTerm),
    If(SourceBody, Box<Self>, Box<Self>),
}

#[derive(Debug)]
pub struct RankedDefinition {
    pub binding: usize,
    pub name: String,
    pub parameters: Vec<Ty>,
    pub result: Option<Ty>,
    pub requirements: Vec<Predicate>,
    pub rank: SourceTerm,
    pub body: RankedExpression,
}

#[derive(Clone)]
pub(in crate::proof) struct RankedScope {
    pub binding: usize,
    pub name: String,
    pub rank: Linear,
}

pub(in crate::proof) struct RankedSymbol {
    pub binding: usize,
    pub name: String,
    arguments: Vec<RankedArgument>,
    pub value: Linear,
}

#[derive(Clone, PartialEq, Eq)]
enum RankedArgument {
    Integer(Linear),
    Sequence {
        recipe: Box<LogicalSequence>,
        length: Linear,
        byte_window: Option<SequencePoint>,
    },
}

impl Checker<'_> {
    fn ranked_byte_window(
        &mut self,
        state: &mut State,
        sequence: &LogicalSequence,
    ) -> Check<Option<SequencePoint>> {
        match sequence {
            LogicalSequence::View { place, .. } => Ok(Some(place.base.clone())),
            LogicalSequence::Slice {
                sequence, first, ..
            } => {
                let Some(mut point) = self.ranked_byte_window(state, sequence)? else {
                    return Ok(None);
                };
                // The caller has already checked the slice bounds. Resolve its
                // exact start in the same snapshot before comparing windows.
                let offset = match first.as_ref() {
                    LogicalTerm::Free(offset) => offset.clone(),
                    start => self.eval_quantified_term(state, start, &[])?,
                };
                point.index = point.index.add(offset)?;
                Ok(Some(point))
            }
            _ => Ok(None),
        }
    }

    fn evaluate_ranked_body(
        &mut self,
        mut state: State,
        expression: &RankedExpression,
    ) -> Check<Vec<(State, Linear)>> {
        self.step()?;
        match expression {
            RankedExpression::Term(input) => {
                let term = self.resolve_quantified_term(&mut state, input, false)?;
                let mut outcomes = Vec::new();
                for mut state in self.split_quantified_read(state, &term, &[])? {
                    let value = self.eval_quantified_term(&mut state, &term, &[])?;
                    outcomes.push((state, value));
                    path_limit(&mut outcomes)?;
                }
                Ok(outcomes)
            }
            RankedExpression::If(test, yes, no) => {
                let guard = self.resolve_quantified_body(&mut state, test, false)?;
                let mut outcomes = Vec::new();
                for (truth, branch) in [(true, yes), (false, no)] {
                    for admitted in self.assume_quantified(state.clone(), &guard, &[], truth)? {
                        outcomes.extend(self.evaluate_ranked_body(admitted, branch)?);
                        path_limit(&mut outcomes)?;
                    }
                }
                Ok(outcomes)
            }
        }
    }

    pub(super) fn require_quantified_word(
        &mut self,
        state: &State,
        ty: Ty,
        value: &Linear,
        diagnostic: &str,
    ) -> Check<()> {
        let (lower, upper) = ty
            .integer_range()
            .ok_or("ranked model word must be an integer scalar")?;
        self.prove_nonnegative(
            state,
            &value.clone().sub(Linear::constant(lower))?,
            diagnostic,
        )?;
        self.prove_nonnegative(
            state,
            &Linear::constant(upper).sub(value.clone())?,
            diagnostic,
        )
    }

    fn enter_ranked_scope(
        &mut self,
        state: &mut State,
        definition: &RankedDefinition,
    ) -> Check<()> {
        let previous = state.ranked_scope.take();
        let rank = self.resolve_quantified_term(state, &definition.rank, false)?;
        let rank = self.eval_quantified_term(state, &rank, &[])?;
        self.prove_nonnegative(state, &rank, "model function rank might be negative")?;
        if let Some(previous) = previous {
            if previous.binding != definition.binding || previous.name != definition.name {
                return Err("ranked definitions support direct self recursion".into());
            }
            let decrease = previous.rank.sub(rank.clone())?.sub(Linear::constant(1))?;
            self.prove_nonnegative(
                state,
                &decrease,
                "recursive model function rank does not decrease",
            )?;
        }
        state.ranked_scope = Some(RankedScope {
            binding: definition.binding,
            name: definition.name.clone(),
            rank,
        });
        Ok(())
    }

    pub(in crate::proof) fn check_ranked_definition(
        &mut self,
        state: State,
        definition: &RankedDefinition,
    ) -> Check<()> {
        self.enable_quantified_reads();
        for mut admitted in self.assume_all(vec![state], &definition.requirements)? {
            self.enter_ranked_scope(&mut admitted, definition)?;
            for (output, value) in self.evaluate_ranked_body(admitted, &definition.body)? {
                if let Some(result) = definition.result {
                    self.require_quantified_word(
                        &output,
                        result,
                        &value,
                        "ranked model result exceeds its declared word type",
                    )?;
                }
            }
        }
        Ok(())
    }

    fn find_ranked_definition(&self, binding: usize, name: &str) -> Check<Arc<RankedDefinition>> {
        self.program
            .proof_lemmas
            .iter()
            .filter_map(|function| function.proof.ranked_definition.as_ref())
            .find(|definition| definition.binding == binding && definition.name == name)
            .cloned()
            .ok_or_else(|| "ranked model definition is unavailable".into())
    }

    fn bind_ranked_arguments(
        &mut self,
        state: &mut State,
        definition: &RankedDefinition,
        arguments: &[LogicalArgument],
        binders: &[Linear],
    ) -> Check<(State, Vec<RankedArgument>)> {
        if definition.parameters.len() != arguments.len() {
            return Err("ranked model argument list disagrees with its declaration".into());
        }
        let mut frame = state.clone();
        frame.locals = Vec::with_capacity(arguments.len());
        frame.ranked_sequences.clear();
        let mut identity = Vec::with_capacity(arguments.len());
        for (slot, (ty, argument)) in definition.parameters.iter().zip(arguments).enumerate() {
            match (ty, argument) {
                (ty, LogicalArgument::Integer(term)) if ty.integer_bits().is_some() => {
                    let value = self.eval_quantified_term(state, term, binders)?;
                    self.require_quantified_word(
                        state,
                        *ty,
                        &value,
                        "ranked model argument exceeds its declared word type",
                    )?;
                    frame.locals.push(Some(Value::Integer(value.clone())));
                    identity.push(RankedArgument::Integer(value));
                }
                (Ty::Slice { element, .. }, LogicalArgument::Sequence(sequence))
                    if *element == sequence.element() =>
                {
                    let length = self.logical_sequence_length(state, sequence, binders)?;
                    self.require_quantified_word(
                        state,
                        Ty::Unsigned(64),
                        &length,
                        "ranked model sequence length exceeds UInt64",
                    )?;
                    let sequence = super::sequence::close_logical_sequence(sequence, binders);
                    let view = match &sequence {
                        LogicalSequence::View { place, .. } => {
                            let identity = self.sequence_version();
                            frame.versions.insert(identity, place.base.version);
                            super::super::Sequence {
                                stable: Some((identity, place.base.index.clone())),
                                length: length.clone(),
                            }
                        }
                        _ => super::super::Sequence::untracked(length.clone()),
                    };
                    frame.locals.push(Some(Value::Sequence(view)));
                    frame.ranked_sequences.insert(slot, sequence.clone());
                    let byte_window = if *element == super::super::Element::Unsigned(8) {
                        self.ranked_byte_window(state, &sequence)?
                    } else {
                        None
                    };
                    identity.push(RankedArgument::Sequence {
                        recipe: Box::new(sequence),
                        length,
                        byte_window,
                    });
                }
                _ => return Err("ranked model argument has the wrong sort".into()),
            }
        }
        frame.facts = state.facts.clone();
        frame.remember_entry();
        Ok((frame, identity))
    }

    fn ranked_arguments_equal(
        &mut self,
        state: &State,
        left: &[RankedArgument],
        right: &[RankedArgument],
    ) -> Check<bool> {
        for (left, right) in left.iter().zip(right) {
            if left == right {
                continue;
            }
            let matches = match (left, right) {
                (RankedArgument::Integer(left), RankedArgument::Integer(right)) => {
                    self.equal_index(state, left, right)?
                }
                (
                    RankedArgument::Sequence {
                        recipe: left,
                        length: left_len,
                        byte_window: left_window,
                    },
                    RankedArgument::Sequence {
                        recipe: right,
                        length: right_len,
                        byte_window: right_window,
                    },
                ) => {
                    if !self.equal_index(state, left_len, right_len)? {
                        false
                    } else if self.ranked_sequences_equal(state, left, right) {
                        true
                    } else if let (Some(left_point), Some(right_point)) =
                        (left_window, right_window)
                    {
                        self.range_holds(
                            state,
                            &RangeEquality::bytes(
                                left_point.clone(),
                                right_point.clone(),
                                left_len.clone(),
                            ),
                        )?
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if !matches {
                return Ok(false);
            }
        }
        Ok(left.len() == right.len())
    }

    fn ranked_sequences_equal(
        &self,
        state: &State,
        left: &LogicalSequence,
        right: &LogicalSequence,
    ) -> bool {
        let element = left.element();
        let ty = element.ty();
        if element != right.element() || ty.integer_bits().is_none() {
            return false;
        }
        let read = |sequence: &LogicalSequence| {
            let index = Box::new(LogicalTerm::Bound(0));
            match sequence {
                LogicalSequence::View { place, .. } => LogicalTerm::Read {
                    sequence: place.clone(),
                    index,
                    ty,
                    projection: None,
                },
                recipe => LogicalTerm::SequenceRead {
                    sequence: Box::new(recipe.clone()),
                    index,
                    ty,
                    projection: None,
                },
            }
        };
        for (from, to) in [(left, right), (right, left)] {
            let pointwise = LogicalBody::Quantify {
                existential: false,
                extent: LogicalTerm::SequenceLength(Box::new(from.clone())),
                body: Box::new(LogicalBody::Compare(
                    Comparison::Equal,
                    read(from),
                    read(to),
                )),
            };
            if state
                .quantified
                .iter()
                .any(|fact| fact.1 && *fact.0 == pointwise)
            {
                return true;
            }
        }
        false
    }

    pub(in crate::proof) fn ranked_values_equal(
        &mut self,
        state: &State,
        left: &Linear,
        right: &Linear,
    ) -> Check<bool> {
        let left = self.ranked_value_aliases(state, left)?;
        if left.is_empty() {
            return Ok(false);
        }
        let right = self.ranked_value_aliases(state, right)?;
        for first in left {
            for &second in &right {
                let first = &self.ranked_symbols[first];
                let second = &self.ranked_symbols[second];
                if first.binding == second.binding && first.name == second.name {
                    let first_arguments = first.arguments.clone();
                    let second_arguments = second.arguments.clone();
                    if self.ranked_arguments_equal(state, &first_arguments, &second_arguments)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    fn ranked_value_aliases(&self, state: &State, value: &Linear) -> Check<Vec<usize>> {
        let mut aliases = Vec::new();
        for (index, ranked) in self.ranked_symbols.iter().enumerate() {
            let difference = value.clone().sub(ranked.value.clone())?;
            if Self::known_affine_guard(state, &Prop::Compare(Comparison::Equal, difference))
                == Some(true)
            {
                aliases.push(index);
            }
        }
        Ok(aliases)
    }

    fn ranked_symbol(
        &mut self,
        state: &mut State,
        binding: usize,
        name: &str,
        identity: Vec<RankedArgument>,
    ) -> Check<Linear> {
        let value = match self.ranked_symbols.iter().find(|entry| {
            entry.binding == binding && entry.name == name && entry.arguments == identity
        }) {
            Some(entry) => entry.value.clone(),
            None => {
                let value = Linear::symbol(self.next_symbol);
                self.next_symbol += 1;
                self.ranked_symbols.push(RankedSymbol {
                    binding,
                    name: name.to_owned(),
                    arguments: identity.clone(),
                    value: value.clone(),
                });
                value
            }
        };
        // Keep application identities stable across branches. Congruence from
        // arithmetic hypotheses holds only on the current path.
        for index in 0..self.ranked_symbols.len() {
            let entry = &self.ranked_symbols[index];
            if entry.binding != binding || entry.name != name || entry.value == value {
                continue;
            }
            let equivalent = entry.value.clone();
            let previous = entry.arguments.clone();
            self.step()?;
            if self.ranked_arguments_equal(state, &identity, &previous)? {
                let difference = value.clone().sub(equivalent)?;
                let reverse = difference.clone().scale(-1)?;
                for fact in [difference, reverse] {
                    if !state.facts.contains(&fact) {
                        state.facts.push(fact);
                    }
                }
            }
        }
        Ok(value)
    }

    fn ranked_application(
        &mut self,
        state: &mut State,
        binding: usize,
        name: &str,
        arguments: &[LogicalArgument],
        binders: &[Linear],
    ) -> Check<(Arc<RankedDefinition>, State, Linear)> {
        let definition = self.find_ranked_definition(binding, name)?;
        let (mut frame, identity) =
            self.bind_ranked_arguments(state, &definition, arguments, binders)?;
        for requirement in &definition.requirements {
            self.require_predicate(
                &mut frame,
                requirement,
                super::super::Code::CallPrecondition,
                "ranked model application does not satisfy its declared domain",
            )?;
        }
        self.enter_ranked_scope(&mut frame, &definition)?;
        let caller_fact_count = state.facts.len();
        let value = self.ranked_symbol(state, binding, name, identity)?;
        frame
            .facts
            .extend_from_slice(&state.facts[caller_fact_count..]);
        if let Some(ty) = definition.result {
            let (lower, upper) = ty
                .integer_range()
                .ok_or("invalid ranked model result sort")?;
            state.interval(&value, lower, upper)?;
            frame.interval(&value, lower, upper)?;
        }
        Ok((definition, frame, value))
    }

    pub(super) fn eval_ranked_call(
        &mut self,
        state: &mut State,
        binding: usize,
        name: &str,
        arguments: &[LogicalArgument],
        binders: &[Linear],
    ) -> Check<Linear> {
        Ok(self
            .ranked_application(state, binding, name, arguments, binders)?
            .2)
    }

    pub(super) fn unfold_ranked_call(
        &mut self,
        mut state: State,
        call: &LogicalTerm,
        truth: bool,
    ) -> Check<Vec<State>> {
        let LogicalTerm::RankedCall {
            binding,
            name,
            arguments,
        } = call
        else {
            return Err("unfold requires a ranked model function application".into());
        };
        let (definition, frame, value) =
            self.ranked_application(&mut state, *binding, name, arguments, &[])?;
        if !truth {
            // The checked total definition supplies this equation for each
            // argument tuple within its declared domain.
            return Ok(Vec::new());
        }
        let mut paths = Vec::new();
        for (derived, result) in self.evaluate_ranked_body(frame, &definition.body)? {
            let equality = Prop::Compare(Comparison::Equal, value.clone().sub(result)?);
            let mut outside = state.clone();
            outside.facts = derived.facts;
            paths.extend(self.assume(outside, &equality, true)?);
            path_limit(&mut paths)?;
        }
        Ok(paths)
    }
}
