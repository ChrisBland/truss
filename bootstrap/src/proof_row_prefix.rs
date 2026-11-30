// Copyright Bret Taylor

//! Version-bound relations over a prefix of initialized record ranks.

use std::collections::BTreeSet;

use crate::linear::Linear;

use super::prefix::PrefixProjection;
use super::sequence::RangeKind;
use super::{
    Check, Checker, Comparison, ProofSequence, ProofStorage, Prop, RangeEquality, Sequence,
    SequencePoint, State, Term,
};

#[derive(Debug)]
pub struct RowFieldSpec {
    pub local: usize,
    pub storage_offset: Option<usize>,
    pub entry: bool,
    pub shift: Option<Box<Term>>,
    pub projection: PrefixProjection,
}

#[derive(Debug)]
pub struct RowWindowSpec {
    pub sequence: ProofSequence,
    pub extent: Option<Box<Term>>,
    pub at: RowFieldSpec,
}

#[derive(Debug)]
pub enum RowRelationSpec {
    Equal {
        left: RowFieldSpec,
        right: RowFieldSpec,
    },
    Bytes {
        destination: RowWindowSpec,
        source: Box<RowWindowSpec>,
        count: RowFieldSpec,
    },
}

#[derive(Debug)]
pub struct RowPrefixSpec {
    pub bound: Term,
    pub witness: Option<Term>,
    pub relation: RowRelationSpec,
}

#[derive(Clone, PartialEq, Eq)]
struct RowField {
    view: Sequence,
    old: bool,
    shift: Linear,
    origin: SequencePoint,
    projection: PrefixProjection,
}

#[derive(Clone, PartialEq, Eq)]
struct RowWindow {
    origin: SequencePoint,
    extent: Linear,
    at: RowField,
}

#[derive(Clone, PartialEq, Eq)]
enum RowRelation {
    Equal(RowField, RowField),
    Bytes {
        destination: RowWindow,
        source: Box<RowWindow>,
        count: RowField,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct RowPrefixEvidence {
    bound: Linear,
    relation: RowRelation,
}

impl Checker<'_> {
    pub(super) fn apply_row_prefix(
        &mut self,
        mut state: State,
        spec: &RowPrefixSpec,
        truth: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let bound = self.proof_term(&mut state, &spec.bound, old)?;
        let witness = spec
            .witness
            .as_ref()
            .map(|term| self.proof_term(&mut state, term, old))
            .transpose()?;
        let one = Linear::constant(1);
        if let Some(witness) = &witness {
            if !self.cache.search_implication(&state.facts, witness)?
                || !self.cache.search_implication(
                    &state.facts,
                    &bound.clone().sub(witness.clone())?.sub(one)?,
                )?
            {
                return if truth {
                    Err("row relation witness may be out of range".into())
                } else {
                    Ok(vec![state])
                };
            }
        } else if self
            .cache
            .search_implication(&state.facts, &bound.clone().scale(-1)?)?
        {
            return Ok(if truth { vec![state] } else { vec![] });
        }

        let relation = match &spec.relation {
            RowRelationSpec::Equal { left, right } => RowRelation::Equal(
                self.resolve_row_field(&mut state, left, old)?,
                self.resolve_row_field(&mut state, right, old)?,
            ),
            RowRelationSpec::Bytes {
                destination,
                source,
                count,
            } => RowRelation::Bytes {
                destination: self.resolve_row_window(&mut state, destination, old)?,
                source: Box::new(self.resolve_row_window(&mut state, source, old)?),
                count: self.resolve_row_field(&mut state, count, old)?,
            },
        };
        let extent_bounds = relation.extent_bounds(&bound)?;
        for requirement in extent_bounds {
            if truth {
                let Some(path) = state.add_fact(requirement) else {
                    return Ok(vec![]);
                };
                state = path;
            } else if !self.cache.search_implication(&state.facts, &requirement)? {
                return Ok(vec![state]);
            }
        }
        let goal = RowPrefixEvidence { bound, relation };
        if !truth {
            let holds = self.row_prefix_holds(&state, &goal)?
                || match &goal.relation {
                    RowRelation::Equal(left, right) if witness.is_none() => {
                        self.row_field_preserves(&state, left, right, &goal.bound)?
                    }
                    _ => false,
                };
            return Ok(if holds { vec![] } else { vec![state] });
        }
        if let Some(witness) = witness {
            return self.row_instance(&mut state, &goal.relation, &witness, true);
        }
        if state.row_prefixes.contains(&goal) {
            return Ok(vec![state]);
        }
        if state.row_prefixes.len() == 32 {
            return Err("quantified row relation budget exhausted".into());
        }
        state.row_prefixes.push(goal);
        Ok(vec![state])
    }

    fn resolve_row_field(
        &mut self,
        state: &mut State,
        field: &RowFieldSpec,
        old: bool,
    ) -> Check<RowField> {
        let entry = old || field.entry;
        let element = field.projection.element()?;
        let view = match field.storage_offset {
            Some(offset) => {
                state
                    .storage_owner(
                        ProofStorage {
                            local: field.local,
                            offset: Some(offset),
                            old: entry,
                        },
                        element,
                    )?
                    .initialized
            }
            None => state.local_at(field.local, entry)?.sequence_view()?,
        };
        let shift = field
            .shift
            .as_ref()
            .map(|term| self.proof_term(state, term, old))
            .transpose()?
            .unwrap_or_else(|| Linear::constant(0));
        let origin = state
            .sequence_point(&view, shift.clone(), entry)?
            .ok_or("quantified row fields require tracked record views")?;
        Ok(RowField {
            view,
            old: entry,
            shift,
            origin,
            projection: field.projection,
        })
    }

    fn resolve_row_window(
        &mut self,
        state: &mut State,
        window: &RowWindowSpec,
        old: bool,
    ) -> Check<RowWindow> {
        let mut sequence = window.sequence;
        sequence.old |= old;
        let view = self.byte_sequence_view(state, sequence)?;
        let extent = window
            .extent
            .as_ref()
            .map(|term| self.proof_term(state, term, old))
            .transpose()?
            .unwrap_or_else(|| view.length.clone());
        let origin = state
            .sequence_point(&view, Linear::constant(0), sequence.old)?
            .ok_or("quantified byte relations require tracked byte views")?;
        self.prove_nonnegative(state, &extent, "quantified byte prefix has negative extent")?;
        self.prove_nonnegative(
            state,
            &view.length.clone().sub(extent.clone())?,
            "quantified byte prefix may exceed its view",
        )?;
        Ok(RowWindow {
            origin,
            extent,
            at: self.resolve_row_field(state, &window.at, old)?,
        })
    }

    fn row_prefix_holds(&mut self, state: &State, goal: &RowPrefixEvidence) -> Check<bool> {
        if self.row_prefix_covers(state, goal, &goal.bound)? {
            return Ok(true);
        }
        let last = goal.bound.clone().sub(Linear::constant(1))?;
        let Some(mut nonempty) = state.clone().add_fact(last.clone()) else {
            return Ok(true);
        };
        if self.row_prefix_covers(&nonempty, goal, &last)?
            && self.row_point_holds(&mut nonempty, &goal.relation, &last)?
        {
            return Ok(true);
        }
        self.row_replacement_holds(&mut nonempty, goal)
    }

    fn row_point_holds(
        &mut self,
        state: &mut State,
        relation: &RowRelation,
        rank: &Linear,
    ) -> Check<bool> {
        let failures = self.row_instance(state, relation, rank, false)?;
        for failure in failures {
            if !self
                .cache
                .search_implication(&failure.facts, &Linear::constant(-1))?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn row_replacement_holds(
        &mut self,
        state: &mut State,
        goal: &RowPrefixEvidence,
    ) -> Check<bool> {
        let RowRelation::Equal(left, right) = &goal.relation else {
            return Ok(false);
        };
        let mut candidates = BTreeSet::new();
        for field in [left, right] {
            let origin = &field.origin;
            if let Some(write) = self.sequence_writes.get(&origin.version) {
                candidates.insert(write.start.index.clone().sub(origin.index.clone())?);
            }
            let kind = RangeKind::PreservedElements(field.projection.element()?);
            for frame in state.ranges.iter().filter(|frame| frame.kind == kind) {
                for endpoint in [&frame.destination, &frame.source] {
                    if endpoint == origin {
                        candidates.insert(frame.count.clone());
                    }
                }
            }
        }
        let one = Linear::constant(1);
        for rank in candidates {
            self.step()?;
            let after = rank.clone().add(one.clone())?;
            let tail = goal.bound.clone().sub(after.clone())?;
            if !self.cache.search_implication(&state.facts, &rank)?
                || !self.cache.search_implication(&state.facts, &tail)?
            {
                continue;
            }
            let mut framed = false;
            for prior in &state.row_prefixes {
                self.step()?;
                let RowRelation::Equal(prior_left, prior_right) = &prior.relation else {
                    continue;
                };
                if self.cache.search_implication(
                    &state.facts,
                    &prior.bound.clone().sub(goal.bound.clone())?,
                )? && self.row_field_preserves(state, left, prior_left, &rank)?
                    && self.row_field_preserves(state, right, prior_right, &rank)?
                    && self.row_field_preserves_at(state, left, prior_left, &after, &tail)?
                    && self.row_field_preserves_at(state, right, prior_right, &after, &tail)?
                {
                    framed = true;
                    break;
                }
            }
            if framed && self.row_point_holds(state, &goal.relation, &rank)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn row_prefix_covers(
        &mut self,
        state: &State,
        goal: &RowPrefixEvidence,
        count: &Linear,
    ) -> Check<bool> {
        if self
            .cache
            .search_implication(&state.facts, &count.clone().scale(-1)?)?
        {
            return Ok(true);
        }
        for known in &state.row_prefixes {
            self.step()?;
            if !self
                .cache
                .search_implication(&state.facts, &known.bound.clone().sub(count.clone())?)?
            {
                continue;
            }
            let same = match (&goal.relation, &known.relation) {
                (RowRelation::Equal(left, right), RowRelation::Equal(prior_left, prior_right)) => {
                    self.row_field_preserves(state, left, prior_left, count)?
                        && self.row_field_preserves(state, right, prior_right, count)?
                }
                (
                    RowRelation::Bytes {
                        destination,
                        source,
                        count: width,
                    },
                    RowRelation::Bytes {
                        destination: prior_destination,
                        source: prior_source,
                        count: prior_width,
                    },
                ) => {
                    self.row_field_preserves(state, width, prior_width, count)?
                        && self.row_window_preserves(
                            state,
                            destination,
                            prior_destination,
                            count,
                        )?
                        && self.row_window_preserves(state, source, prior_source, count)?
                }
                _ => false,
            };
            if same {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn row_field_preserves(
        &mut self,
        state: &State,
        requested: &RowField,
        known: &RowField,
        count: &Linear,
    ) -> Check<bool> {
        self.row_field_preserves_at(state, requested, known, &Linear::constant(0), count)
    }

    fn row_field_preserves_at(
        &mut self,
        state: &State,
        requested: &RowField,
        known: &RowField,
        start: &Linear,
        count: &Linear,
    ) -> Check<bool> {
        if requested.projection != known.projection {
            return Ok(false);
        }
        self.frame_range_holds(
            state,
            RangeEquality {
                kind: RangeKind::PreservedElements(requested.projection.element()?),
                destination: requested.origin.advance(start)?,
                source: known.origin.advance(start)?,
                count: count.clone(),
            },
        )
    }

    fn row_window_preserves(
        &mut self,
        state: &State,
        requested: &RowWindow,
        known: &RowWindow,
        count: &Linear,
    ) -> Check<bool> {
        if !self.row_field_preserves(state, &requested.at, &known.at, count)?
            || !self.cache.search_implication(
                &state.facts,
                &requested.extent.clone().sub(known.extent.clone())?,
            )?
        {
            return Ok(false);
        }
        self.frame_range_holds(
            state,
            RangeEquality::bytes(
                requested.origin.clone(),
                known.origin.clone(),
                known.extent.clone(),
            ),
        )
    }

    fn row_instance(
        &mut self,
        state: &mut State,
        relation: &RowRelation,
        rank: &Linear,
        truth: bool,
    ) -> Check<Vec<State>> {
        match relation {
            RowRelation::Equal(left, right) => {
                let left = self.row_value(state, left, rank)?;
                let right = self.row_value(state, right, rank)?;
                let Some(state) = self.index_read_equalities(state.clone())? else {
                    return Ok(vec![]);
                };
                self.assume(
                    state,
                    &Prop::Compare(Comparison::Equal, left.sub(right)?),
                    truth,
                )
            }
            RowRelation::Bytes {
                destination,
                source,
                count,
            } => {
                let count = self.row_value(state, count, rank)?;
                let at = self.row_value(state, &destination.at, rank)?;
                let offset = self.row_value(state, &source.at, rank)?;
                let range = RangeEquality::bytes(
                    destination.origin.advance(&at)?,
                    source.origin.advance(&offset)?,
                    count.clone(),
                );
                let Some(state) = self.index_read_equalities(state.clone())? else {
                    return Ok(vec![]);
                };
                self.apply_sequence_range(
                    state,
                    Some(range),
                    [
                        (
                            destination.extent.clone().sub(at)?.sub(count.clone())?,
                            "quantified same_bytes destination exceeds its bounded view",
                        ),
                        (
                            source.extent.clone().sub(offset)?.sub(count)?,
                            "quantified same_bytes source exceeds its bounded view",
                        ),
                    ],
                    truth,
                )
            }
        }
    }

    fn row_value(&mut self, state: &mut State, field: &RowField, rank: &Linear) -> Check<Linear> {
        self.prefix_point(
            state,
            &field.view,
            field.shift.clone().add(rank.clone())?,
            field.projection,
            field.old,
        )
    }
}

impl RowRelation {
    fn extent_bounds(&self, bound: &Linear) -> Check<Vec<Linear>> {
        let fields = match self {
            Self::Equal(left, right) => vec![left, right],
            Self::Bytes {
                destination,
                source,
                count,
            } => vec![&destination.at, &source.at, count],
        };
        fields
            .into_iter()
            .try_fold(Vec::new(), |mut bounds, field| {
                bounds.push(field.shift.clone());
                bounds.push(
                    field
                        .view
                        .length
                        .clone()
                        .sub(field.shift.clone())?
                        .sub(bound.clone())?,
                );
                Ok(bounds)
            })
    }
}
