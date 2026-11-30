// Copyright Bret Taylor

//! Evaluate erased sequence expressions at bounded symbolic indices.

use super::{
    Check, Checker, Comparison, Linear, LogicalBody, LogicalSequence, LogicalTerm, ObservedView,
    Prop, QuantifiedAction, QuantifiedBody, QuantifiedPlace, QuantifiedTerm, SourceSequence, State,
    Ty, close_quantified_term, path_limit,
};
use crate::proof::{Element, Function, Predicate, RangeEquality, Sequence, SequencePoint, Term};

fn scalar_update(summary: &Predicate, slot: usize, element: Element) -> Option<(&Term, &Term)> {
    let mut pending = vec![summary];
    while let Some(predicate) = pending.pop() {
        match predicate {
            Predicate::And(left, right) => pending.extend([right.as_ref(), left.as_ref()]),
            Predicate::Quantified(claim) if matches!(claim.action, QuantifiedAction::Claim) => {
                if let Some(update) = snapshot_update(&claim.formula, slot, element) {
                    return Some(update);
                }
            }
            _ => {}
        }
    }
    None
}

fn snapshot_update(
    formula: &QuantifiedBody<Term, QuantifiedPlace>,
    slot: usize,
    element: Element,
) -> Option<(&Term, &Term)> {
    let is_place = |place: &QuantifiedPlace, old| {
        place.local == slot && place.field.is_none() && place.element == element && place.old == old
    };
    let is_view = |sequence: &SourceSequence, old| match sequence {
        SourceSequence::View {
            place,
            element: actual,
        } => *actual == element && is_place(place, old),
        _ => false,
    };
    let QuantifiedBody::And(lengths, points) = formula else {
        return None;
    };
    let QuantifiedBody::Compare(
        Comparison::Equal,
        QuantifiedTerm::SequenceLength(current),
        QuantifiedTerm::SequenceLength(updated),
    ) = lengths.as_ref()
    else {
        return None;
    };
    let QuantifiedBody::Quantify {
        existential: false,
        extent: QuantifiedTerm::SequenceLength(extent),
        body,
    } = points.as_ref()
    else {
        return None;
    };
    let QuantifiedBody::Compare(
        Comparison::Equal,
        QuantifiedTerm::Read {
            sequence: current_point,
            index: first,
            ty: left,
            projection: None,
        },
        QuantifiedTerm::SequenceRead {
            sequence: updated_point,
            index: second,
            ty: right,
            projection: None,
        },
    ) = body.as_ref()
    else {
        return None;
    };
    if !is_view(current, false)
        || !is_view(extent, false)
        || !is_place(current_point, false)
        || *left != element.ty()
        || left != right
        || !matches!(first.as_ref(), QuantifiedTerm::Bound(0))
        || !matches!(second.as_ref(), QuantifiedTerm::Bound(0))
    {
        return None;
    }
    let update = |candidate: &SourceSequence| {
        let SourceSequence::Update {
            sequence,
            index,
            value,
        } = candidate
        else {
            return false;
        };
        is_view(sequence, true)
            && matches!(index.as_ref(), QuantifiedTerm::Free(_))
            && matches!(value.as_ref(), QuantifiedTerm::Free(_))
    };
    if !update(updated) || !update(updated_point) {
        return None;
    }
    let SourceSequence::Update { index, value, .. } = updated.as_ref() else {
        return None;
    };
    let SourceSequence::Update {
        index: point,
        value: payload,
        ..
    } = updated_point.as_ref()
    else {
        return None;
    };
    let (
        QuantifiedTerm::Free(index),
        QuantifiedTerm::Free(value),
        QuantifiedTerm::Free(point),
        QuantifiedTerm::Free(payload),
    ) = (
        index.as_ref(),
        value.as_ref(),
        point.as_ref(),
        payload.as_ref(),
    )
    else {
        return None;
    };
    let equal = |a: &Term, b: &Term| match (a, b) {
        (Term::Local(x), Term::Local(y)) => x == y,
        (Term::Constant(x), Term::Constant(y)) => x == y,
        _ => false,
    };
    (equal(index, point) && equal(value, payload)).then_some((index, value))
}

impl Checker<'_> {
    /// The negation of a bounded differing-byte witness identifies two
    /// equal windows when both reads use the same binder as their offset.
    pub(in crate::proof) fn record_byte_window_agreement(
        &mut self,
        state: &mut State,
        mismatch: &LogicalBody,
    ) -> Check<bool> {
        let LogicalBody::Quantify {
            existential: true,
            extent,
            body,
        } = mismatch
        else {
            return Ok(false);
        };
        let LogicalBody::Compare(Comparison::NotEqual, left, right) = body.as_ref() else {
            return Ok(false);
        };
        if !self.knows_signed_quantified(state, mismatch, false) {
            return Ok(false);
        }
        let count = self.eval_quantified_term(state, extent, &[])?;
        if !self.cache.search_implication(&state.facts, &count)? {
            return Ok(false);
        }
        let left = self.closed_byte_window(state, left, &count)?;
        let right = self.closed_byte_window(state, right, &count)?;
        let (Some(left), Some(right)) = (left, right) else {
            return Ok(false);
        };
        state.add_range(RangeEquality::bytes(left, right, count))?;
        Ok(true)
    }

    fn closed_byte_window(
        &mut self,
        state: &mut State,
        term: &LogicalTerm,
        count: &Linear,
    ) -> Check<Option<SequencePoint>> {
        let LogicalTerm::Read {
            sequence,
            index,
            ty: Ty::Unsigned(8),
            projection: None,
        } = term
        else {
            return Ok(None);
        };
        let start = match index.as_ref() {
            LogicalTerm::Bound(0) => Linear::constant(0),
            LogicalTerm::Add(start, binder) if matches!(binder.as_ref(), LogicalTerm::Bound(0)) => {
                self.eval_quantified_term(state, start, &[])?
            }
            _ => return Ok(None),
        };
        let spare = sequence
            .length
            .clone()
            .sub(start.clone())?
            .sub(count.clone())?;
        if !self.cache.search_implication(&state.facts, &start)?
            || !self.cache.search_implication(&state.facts, &spare)?
        {
            return Ok(None);
        }
        Ok(Some(sequence.base.advance(&start)?))
    }

    /// Publish a checked exact slice summary as an observation of the caller's
    /// backing storage. The caller's write permission still covers the loan.
    pub(in crate::proof) fn publish_subview_summary(
        &mut self,
        state: &mut State,
        callee_state: &mut State,
        function: &Function,
        slot: usize,
        view: &Sequence,
    ) -> Check<bool> {
        if !self.tracks_reads || function.proof.writes != [slot] {
            return Ok(false);
        }
        let Ty::Slice {
            element: element @ Element::Unsigned(8 | 64),
            mutable: true,
        } = function.locals[slot]
        else {
            return Ok(false);
        };
        let Some((_, summary)) = &function.proof.ensures else {
            return Ok(false);
        };
        let Some((index, value)) = scalar_update(summary, slot, element) else {
            return Ok(false);
        };
        let admitted = |term: &Term, ty: Ty| match term {
            Term::Local(local) => *local < function.parameters && function.locals[*local] == ty,
            Term::Constant(value) => ty
                .integer_range()
                .is_some_and(|(lo, hi)| (lo..=hi).contains(value)),
            _ => false,
        };
        if !admitted(index, Ty::Unsigned(64)) || !admitted(value, element.ty()) {
            return Ok(false);
        }
        let at = self.proof_term(callee_state, index, false)?;
        let value = self.proof_term(callee_state, value, false)?;
        self.require_quantified_index(callee_state, &at, &view.length)?;
        self.write_sequence(state, view, at, &value, element.ty())?;
        Ok(true)
    }
}

impl SourceSequence {
    pub(crate) fn entry_observation(self) -> Self {
        let sequence = |value: Box<Self>| Box::new(value.entry_observation());
        match self {
            Self::View { mut place, element } => {
                place.old = true;
                Self::View { place, element }
            }
            Self::Empty { .. } => self,
            Self::Singleton { element, value } => Self::Singleton {
                element,
                value: Box::new(value.entry_observation()),
            },
            Self::Update {
                sequence: base,
                index,
                value,
            } => Self::Update {
                sequence: sequence(base),
                index: Box::new(index.entry_observation()),
                value: Box::new(value.entry_observation()),
            },
            Self::Slice {
                sequence: base,
                first,
                end,
            } => Self::Slice {
                sequence: sequence(base),
                first: Box::new(first.entry_observation()),
                end: Box::new(end.entry_observation()),
            },
            Self::Concat { left, right } => Self::Concat {
                left: sequence(left),
                right: sequence(right),
            },
        }
    }

    pub(super) fn contains_record_index(&self) -> bool {
        match self {
            Self::View { .. } | Self::Empty { .. } => false,
            Self::Singleton { value, .. } => value.contains_record_index(),
            Self::Update {
                sequence,
                index,
                value,
            } => {
                sequence.contains_record_index()
                    || index.contains_record_index()
                    || value.contains_record_index()
            }
            Self::Slice {
                sequence,
                first,
                end,
            } => {
                sequence.contains_record_index()
                    || first.contains_record_index()
                    || end.contains_record_index()
            }
            Self::Concat { left, right } => {
                left.contains_record_index() || right.contains_record_index()
            }
        }
    }
}

pub(super) fn close_logical_sequence(
    value: &LogicalSequence,
    locals: &[Linear],
) -> LogicalSequence {
    let sequence = |value: &LogicalSequence| Box::new(close_logical_sequence(value, locals));
    let term = |value: &LogicalTerm| Box::new(close_quantified_term(value, locals));
    match value {
        LogicalSequence::View { place, element } => LogicalSequence::View {
            place: place.clone(),
            element: *element,
        },
        LogicalSequence::Empty { element } => LogicalSequence::Empty { element: *element },
        LogicalSequence::Singleton { element, value } => LogicalSequence::Singleton {
            element: *element,
            value: term(value),
        },
        LogicalSequence::Update {
            sequence: base,
            index,
            value,
        } => LogicalSequence::Update {
            sequence: sequence(base),
            index: term(index),
            value: term(value),
        },
        LogicalSequence::Slice {
            sequence: base,
            first,
            end,
        } => LogicalSequence::Slice {
            sequence: sequence(base),
            first: term(first),
            end: term(end),
        },
        LogicalSequence::Concat { left, right } => LogicalSequence::Concat {
            left: sequence(left),
            right: sequence(right),
        },
    }
}

impl Checker<'_> {
    pub(super) fn observe_quantified_place(
        state: &mut State,
        place: QuantifiedPlace,
        old: bool,
    ) -> Check<ObservedView> {
        let entry = old || place.old;
        let view = if place.field.is_some() {
            state
                .storage_owner(
                    super::super::ProofStorage {
                        local: place.local,
                        offset: place.field,
                        old: entry,
                    },
                    place.element,
                )?
                .initialized
        } else {
            state.local_at(place.local, entry)?.sequence_view()?
        };
        let base = state
            .sequence_point(&view, Linear::constant(0), entry)?
            .ok_or("proof requires a tracked initialized sequence observation")?;
        Ok(ObservedView {
            base,
            length: view.length,
        })
    }

    pub(super) fn logical_sequence_length(
        &mut self,
        state: &mut State,
        sequence: &LogicalSequence,
        binders: &[Linear],
    ) -> Check<Linear> {
        self.step()?;
        match sequence {
            LogicalSequence::View { place, .. } => Ok(place.length.clone()),
            LogicalSequence::Empty { .. } => Ok(Linear::constant(0)),
            LogicalSequence::Singleton { element, value } => {
                let value = self.eval_quantified_term(state, value, binders)?;
                self.require_logical_value(state, element.ty(), value)?;
                Ok(Linear::constant(1))
            }
            LogicalSequence::Update {
                sequence,
                index,
                value,
            } => {
                let extent = self.logical_sequence_length(state, sequence, binders)?;
                let index = self.eval_quantified_term(state, index, binders)?;
                self.require_quantified_index(state, &index, &extent)?;
                let value = self.eval_quantified_term(state, value, binders)?;
                self.require_logical_value(state, sequence.element().ty(), value)?;
                Ok(extent)
            }
            LogicalSequence::Slice {
                sequence,
                first,
                end,
            } => {
                let extent = self.logical_sequence_length(state, sequence, binders)?;
                let first = self.eval_quantified_term(state, first, binders)?;
                let end = self.eval_quantified_term(state, end, binders)?;
                self.prove_nonnegative(state, &first, "proof slice start can be negative")?;
                self.prove_nonnegative(
                    state,
                    &extent.sub(end.clone())?,
                    "proof slice end exceeds its extent",
                )?;
                let length = end.sub(first)?;
                self.prove_nonnegative(state, &length, "proof slice end precedes its start")?;
                Ok(length)
            }
            LogicalSequence::Concat { left, right } => Ok(self
                .logical_sequence_length(state, left, binders)?
                .add(self.logical_sequence_length(state, right, binders)?)?),
        }
    }

    fn require_logical_value(&mut self, state: &State, ty: Ty, value: Linear) -> Check<()> {
        let (lower, upper) = ty
            .integer_range()
            .ok_or("proof sequence needs an integer element")?;
        self.prove_nonnegative(
            state,
            &value.clone().sub(Linear::constant(lower))?,
            "proof sequence value is below its element range",
        )?;
        self.prove_nonnegative(
            state,
            &Linear::constant(upper).sub(value)?,
            "proof sequence value exceeds its element range",
        )
    }

    pub(super) fn read_logical_sequence(
        &mut self,
        state: &mut State,
        sequence: &LogicalSequence,
        index: Linear,
        selected: (Ty, Option<(Ty, usize)>),
        binders: &[Linear],
    ) -> Check<Linear> {
        self.step()?;
        match sequence {
            LogicalSequence::View { place, .. } => self.eval_quantified_term(
                state,
                &LogicalTerm::Read {
                    sequence: place.clone(),
                    index: Box::new(LogicalTerm::Free(index)),
                    ty: selected.0,
                    projection: selected.1,
                },
                binders,
            ),
            LogicalSequence::Empty { .. } => {
                Err("empty proof sequence has no readable elements".into())
            }
            LogicalSequence::Singleton { value, .. } => {
                self.eval_quantified_term(state, value, binders)
            }
            LogicalSequence::Update {
                sequence,
                index: at,
                value,
            } => {
                let at = self.eval_quantified_term(state, at, binders)?;
                let guard = Prop::Compare(Comparison::Equal, index.clone().sub(at)?);
                match Self::known_affine_guard(state, &guard) {
                    Some(true) => self.eval_quantified_term(state, value, binders),
                    Some(false) => {
                        self.read_logical_sequence(state, sequence, index, selected, binders)
                    }
                    None => Err("proof sequence update needs an index case".into()),
                }
            }
            LogicalSequence::Slice {
                sequence, first, ..
            } => {
                let first = self.eval_quantified_term(state, first, binders)?;
                self.read_logical_sequence(state, sequence, first.add(index)?, selected, binders)
            }
            LogicalSequence::Concat { left, right } => {
                let offset = self.logical_sequence_length(state, left, binders)?;
                let relative = index.clone().sub(offset)?;
                let guard = Prop::Compare(Comparison::Less, relative.clone());
                match Self::known_affine_guard(state, &guard) {
                    Some(true) => self.read_logical_sequence(state, left, index, selected, binders),
                    Some(false) => {
                        self.read_logical_sequence(state, right, relative, selected, binders)
                    }
                    None => Err("proof concatenation needs an index case".into()),
                }
            }
        }
    }

    pub(super) fn split_logical_arguments(
        &mut self,
        state: State,
        sequence: &LogicalSequence,
        binders: &[Linear],
    ) -> Check<Vec<State>> {
        self.step()?;
        match sequence {
            LogicalSequence::View { .. } | LogicalSequence::Empty { .. } => Ok(vec![state]),
            LogicalSequence::Singleton { value, .. } => {
                self.split_quantified_read(state, value, binders)
            }
            LogicalSequence::Update {
                sequence,
                index,
                value,
            }
            | LogicalSequence::Slice {
                sequence,
                first: index,
                end: value,
            } => {
                let mut paths = Vec::new();
                for next in self.split_logical_arguments(state, sequence, binders)? {
                    for path in self.split_quantified_read(next, index, binders)? {
                        paths.extend(self.split_quantified_read(path, value, binders)?);
                        path_limit(&mut paths)?;
                    }
                }
                Ok(paths)
            }
            LogicalSequence::Concat { left, right } => {
                let mut paths = Vec::new();
                for next in self.split_logical_arguments(state, left, binders)? {
                    paths.extend(self.split_logical_arguments(next, right, binders)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
        }
    }

    pub(super) fn split_logical_selection(
        &mut self,
        state: State,
        sequence: &LogicalSequence,
        index: Linear,
        binders: &[Linear],
    ) -> Check<Vec<State>> {
        let mut paths = Vec::new();
        for next in self.split_logical_arguments(state, sequence, binders)? {
            paths.extend(self.split_logical_read(next, sequence, &index, binders)?);
            path_limit(&mut paths)?;
        }
        Ok(paths)
    }

    fn split_logical_read(
        &mut self,
        mut state: State,
        sequence: &LogicalSequence,
        index: &Linear,
        binders: &[Linear],
    ) -> Check<Vec<State>> {
        self.step()?;
        match sequence {
            LogicalSequence::View { place, element } => self.split_quantified_read(
                state,
                &LogicalTerm::Read {
                    sequence: place.clone(),
                    index: Box::new(LogicalTerm::Free(index.clone())),
                    ty: element.ty(),
                    projection: None,
                },
                binders,
            ),
            LogicalSequence::Empty { .. } | LogicalSequence::Singleton { .. } => Ok(vec![state]),
            LogicalSequence::Update {
                sequence,
                index: at,
                ..
            } => {
                let at = self.eval_quantified_term(&mut state, at, binders)?;
                let guard = Prop::Compare(Comparison::Equal, index.clone().sub(at)?);
                let mut paths = self.assume_logical_guard(state.clone(), &guard, true)?;
                for path in self.assume_logical_guard(state, &guard, false)? {
                    paths.extend(self.split_logical_read(path, sequence, index, binders)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
            LogicalSequence::Slice {
                sequence, first, ..
            } => {
                let translated = self
                    .eval_quantified_term(&mut state, first, binders)?
                    .add(index.clone())?;
                self.split_logical_read(state, sequence, &translated, binders)
            }
            LogicalSequence::Concat { left, right } => {
                let offset = self.logical_sequence_length(&mut state, left, binders)?;
                let relative = index.clone().sub(offset)?;
                let guard = Prop::Compare(Comparison::Less, relative.clone());
                let mut paths = Vec::new();
                for path in self.assume_logical_guard(state.clone(), &guard, true)? {
                    paths.extend(self.split_logical_read(path, left, index, binders)?);
                    path_limit(&mut paths)?;
                }
                for path in self.assume_logical_guard(state, &guard, false)? {
                    paths.extend(self.split_logical_read(path, right, &relative, binders)?);
                    path_limit(&mut paths)?;
                }
                Ok(paths)
            }
        }
    }

    pub(super) fn assume_logical_guard(
        &mut self,
        state: State,
        guard: &Prop,
        truth: bool,
    ) -> Check<Vec<State>> {
        match Self::known_affine_guard(&state, guard) {
            Some(known) => Ok((known == truth).then_some(state).into_iter().collect()),
            None => self.assume(state, guard, truth),
        }
    }
}
