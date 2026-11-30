// Copyright Bret Taylor

//! Inductive proof of newest-first bucket chains over versioned row and bucket views.
//!
//! For each bucket, its head is the greatest one-based marker of a row whose
//! key reduces to that bucket. Each initialized next link is the greatest
//! strictly earlier marker in the same bucket, or zero if there is none.
//! A cursor records membership in the selected chain, including its zero
//! sentinel, and that every matching key is at or below the cursor.

use super::probe_index::ProbeOperand;
use super::{
    Check, Checker, Comparison, PrefixProjection, PrefixRhs, PrefixSpec, Sequence, SequencePoint,
    SequenceSpan, State, Term,
};
use crate::{
    ir::{Binary, Element, Ty},
    linear::Linear,
};

const WORD: Ty = Ty::Unsigned(64);
const CHAIN_FACT_LIMIT: usize = 48;

#[derive(Debug)]
pub(crate) enum ChainClaim {
    Index,
    IndexOrEmpty,
    Prepend {
        home: Term,
    },
    Refresh {
        index: Term,
    },
    Cursor {
        key: Term,
        home: Term,
        link: Term,
    },
    Advance {
        key: Term,
        home: Term,
        previous: Term,
        link: Term,
    },
    Absent {
        key: Term,
        home: Term,
    },
}

#[derive(Debug)]
pub(crate) struct ChainSpec {
    pub rows: ProbeOperand,
    pub buckets: ProbeOperand,
    pub used: Term,
    pub layout: ChainLayout,
    pub claim: ChainClaim,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ChainLayout {
    pub row: Element,
    pub bucket: Element,
    pub key: usize,
    pub head: usize,
    pub next: usize,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct ChainFact {
    rows: SequencePoint,
    buckets: SequencePoint,
    slots: Linear,
    row_extent: Linear,
    or_empty: bool,
    used: Linear,
    layout: ChainLayout,
    cursor: Option<ChainCursor>,
}

#[derive(Clone, PartialEq, Eq)]
struct ChainCursor {
    key: Linear,
    home: Linear,
    link: Linear,
}

impl Checker<'_> {
    pub(super) fn apply_chain(
        &mut self,
        mut state: State,
        spec: &ChainSpec,
        truth: bool,
    ) -> Check<Vec<State>> {
        let rows = spec.rows.sequence(&mut state)?;
        let buckets = spec.buckets.sequence(&mut state)?;
        let origin = |view: &Sequence| -> Check<SequencePoint> {
            state
                .sequence_point(view, Linear::constant(0), false)?
                .ok_or_else(|| "chain proof requires a tracked sequence backing".into())
        };
        let row_point = origin(&rows)?;
        let bucket_point = origin(&buckets)?;
        let used = self.proof_term(&mut state, &spec.used, false)?;
        let zero = Linear::constant(0);
        let one = Linear::constant(1);
        let indexed = ChainFact {
            rows: row_point,
            buckets: bucket_point,
            slots: buckets.length.clone(),
            row_extent: rows.length.clone(),
            or_empty: matches!(spec.claim, ChainClaim::IndexOrEmpty),
            used: used.clone(),
            layout: spec.layout,
            cursor: None,
        };
        let mut goal = indexed.clone();
        match &spec.claim {
            ChainClaim::Prepend { .. } => goal.used = used.clone().add(one.clone())?,
            ChainClaim::Cursor { key, home, link }
            | ChainClaim::Advance {
                key, home, link, ..
            } => {
                goal.cursor = Some(ChainCursor {
                    key: self.proof_term(&mut state, key, false)?,
                    home: self.proof_term(&mut state, home, false)?,
                    link: self.proof_term(&mut state, link, false)?,
                });
            }
            ChainClaim::Absent { key, home } => {
                goal.cursor = Some(ChainCursor {
                    key: self.proof_term(&mut state, key, false)?,
                    home: self.proof_term(&mut state, home, false)?,
                    link: zero.clone(),
                });
            }
            _ => (),
        }
        if truth {
            if let ChainClaim::Absent { key, .. } = &spec.claim {
                let record = spec.layout.row.ty();
                let no_keys = Self::chain_prefix(
                    spec.rows,
                    spec.used.clone(),
                    PrefixProjection::Record {
                        offset: spec.layout.key,
                        ty: WORD,
                        record,
                    },
                    Comparison::NotEqual,
                    key.clone(),
                );
                return self.apply_prefix(state, &no_keys, true, false);
            }
            if matches!(spec.claim, ChainClaim::Index | ChainClaim::IndexOrEmpty) {
                let row_space = goal.row_extent.clone().sub(used.clone())?;
                for fact in [used.clone(), row_space] {
                    if !state.facts.contains(&fact) {
                        let Some(next) = state.add_fact(fact) else {
                            return Ok(vec![]);
                        };
                        state = next;
                    }
                }
            }
            if matches!(spec.claim, ChainClaim::Index) {
                let upper = goal.slots.clone().sub(used.clone())?;
                if !state.facts.contains(&upper) {
                    let Some(next) = state.add_fact(upper) else {
                        return Ok(vec![]);
                    };
                    state = next;
                }
                let heads = Self::chain_prefix(
                    spec.buckets,
                    Self::chain_length(spec.buckets),
                    PrefixProjection::Record {
                        offset: spec.layout.head,
                        ty: WORD,
                        record: spec.layout.bucket.ty(),
                    },
                    Comparison::LessEqual,
                    spec.used.clone(),
                );
                let mut links = Self::chain_prefix(
                    spec.buckets,
                    spec.used.clone(),
                    PrefixProjection::Record {
                        offset: spec.layout.next,
                        ty: WORD,
                        record: spec.layout.bucket.ty(),
                    },
                    Comparison::LessEqual,
                    Term::Constant(0),
                );
                links.rhs = PrefixRhs::Index;
                let mut heads_paths = self.apply_prefix(state, &heads, true, false)?;
                let Some(heads_state) = heads_paths.pop() else {
                    return Ok(vec![]);
                };
                let mut link_paths = self.apply_prefix(heads_state, &links, true, false)?;
                let Some(links_state) = link_paths.pop() else {
                    return Ok(vec![]);
                };
                state = links_state;
            }
            if !state.chains.contains(&goal) {
                if state.chains.len() == CHAIN_FACT_LIMIT {
                    return Err("chain proof fact budget exhausted".into());
                }
                state.chains.push(goal);
            }
            return Ok(vec![state]);
        }
        let known = self.chain_known(&state, &goal)?;
        if known {
            return Ok(vec![]);
        }
        if matches!(spec.claim, ChainClaim::IndexOrEmpty)
            && self.equal_index(&state, &goal.slots, &zero)?
            && self.chain_count_fit(&state, &goal.used, &goal.row_extent)?
        {
            return Ok(vec![]);
        }
        if !self.chain_bounds(&state, &goal, &rows.length)? {
            return Ok(vec![state]);
        }
        let proved = match &spec.claim {
            ChainClaim::Index | ChainClaim::IndexOrEmpty => {
                let heads = Self::chain_prefix(
                    spec.buckets,
                    Self::chain_length(spec.buckets),
                    PrefixProjection::Record {
                        offset: spec.layout.head,
                        ty: WORD,
                        record: spec.layout.bucket.ty(),
                    },
                    Comparison::LessEqual,
                    Term::Constant(0),
                );
                self.equal_index(&state, &goal.used, &zero)?
                    && self
                        .apply_prefix(state.clone(), &heads, false, false)?
                        .is_empty()
            }
            ChainClaim::Prepend { home } => {
                let home = self.proof_term(&mut state, home, false)?;
                self.chain_prepend(&state, &indexed, &goal, &home)?
            }
            ChainClaim::Refresh { index } => {
                let index = self.proof_term(&mut state, index, false)?;
                self.chain_refresh(&state, &goal, &index)?
            }
            ChainClaim::Cursor { .. } => {
                let cursor = goal.cursor.as_ref().unwrap();
                let head = self.chain_field(
                    &state,
                    &goal.buckets,
                    &cursor.home,
                    goal.layout.bucket,
                    goal.layout.head,
                )?;
                self.chain_known(&state, &indexed)?
                    && self.chain_home(&state, &cursor.key, &goal.slots, &cursor.home)?
                    && self.chain_field_matches(&state, head, &cursor.link)?
            }
            ChainClaim::Advance { previous, .. } => {
                let previous = self.proof_term(&mut state, previous, false)?;
                let row = previous.clone().sub(one.clone())?;
                let cursor = goal.cursor.as_ref().unwrap();
                let mut prior = goal.clone();
                prior.cursor.as_mut().unwrap().link = previous;
                let key =
                    self.chain_field(&state, &goal.rows, &row, goal.layout.row, goal.layout.key)?;
                let next = self.chain_field(
                    &state,
                    &goal.buckets,
                    &row,
                    goal.layout.bucket,
                    goal.layout.next,
                )?;
                let in_range = self.chain_index_in(&state, &row, &goal.used)?;
                let known_prior = self.chain_known(&state, &prior)?;
                let unequal = match key {
                    Some(key) => {
                        let difference = key.sub(cursor.key.clone())?;
                        self.cache.search_implication(
                            &state.facts,
                            &difference.clone().sub(one.clone())?,
                        )? || self.cache.search_implication(
                            &state.facts,
                            &difference.scale(-1)?.sub(one.clone())?,
                        )?
                    }
                    None => false,
                };
                in_range
                    && known_prior
                    && unequal
                    && self.chain_field_matches(&state, next, &cursor.link)?
            }
            ChainClaim::Absent { .. } => false,
        };
        Ok(if proved { vec![] } else { vec![state] })
    }

    fn chain_length(operand: ProbeOperand) -> Term {
        if let Some(offset) = operand.offset {
            Term::Field {
                local: operand.local,
                offset: offset + 1,
                ty: WORD,
            }
        } else {
            Term::Length(operand.local)
        }
    }

    fn chain_prefix(
        operand: ProbeOperand,
        bound: Term,
        projection: PrefixProjection,
        comparison: Comparison,
        threshold: Term,
    ) -> PrefixSpec {
        PrefixSpec {
            local: operand.local,
            storage_offset: operand.offset,
            entry: false,
            bound,
            shift: None,
            projection,
            comparison,
            rhs: PrefixRhs::Fixed(threshold),
            lower: None,
            excluded: None,
            mask: None,
            witness: None,
        }
    }

    fn chain_count_fit(&mut self, state: &State, count: &Linear, extent: &Linear) -> Check<bool> {
        Ok(self.cache.search_implication(&state.facts, count)?
            && self
                .cache
                .search_implication(&state.facts, &extent.clone().sub(count.clone())?)?)
    }

    fn chain_bounds(&mut self, state: &State, fact: &ChainFact, rows: &Linear) -> Check<bool> {
        Ok(self.chain_count_fit(state, &fact.used, rows)?
            && self
                .cache
                .search_implication(&state.facts, &fact.slots.clone().sub(fact.used.clone())?)?)
    }

    fn chain_index_in(&mut self, state: &State, index: &Linear, length: &Linear) -> Check<bool> {
        Ok(self.cache.search_implication(&state.facts, index)?
            && self.cache.search_implication(
                &state.facts,
                &length
                    .clone()
                    .sub(index.clone())?
                    .sub(Linear::constant(1))?,
            )?)
    }

    fn chain_frame(
        &mut self,
        state: &State,
        current: &SequencePoint,
        previous: &SequencePoint,
        count: &Linear,
        element: Element,
    ) -> Check<bool> {
        if current == previous {
            return Ok(true);
        }
        if current.index != previous.index {
            return Ok(false);
        }
        self.aligned_frame_holds(
            state,
            SequenceSpan {
                start: current.clone(),
                count: count.clone(),
            },
            previous.version,
            element,
        )
    }

    fn chain_known(&mut self, state: &State, goal: &ChainFact) -> Check<bool> {
        for previous in &state.chains {
            self.step()?;
            if previous.layout != goal.layout
                || !self.equal_index(state, &previous.used, &goal.used)?
                || !self.equal_index(state, &previous.slots, &goal.slots)?
                || previous.or_empty
                    && !goal.or_empty
                    && !self.cache.search_implication(
                        &state.facts,
                        &goal.slots.clone().sub(Linear::constant(1))?,
                    )?
            {
                continue;
            }
            let matching_cursor = match (&previous.cursor, &goal.cursor) {
                (None, None) => true,
                (Some(before), Some(after)) => {
                    self.equal_index(state, &before.key, &after.key)?
                        && self.equal_index(state, &before.home, &after.home)?
                        && self.equal_index(state, &before.link, &after.link)?
                }
                _ => false,
            };
            if matching_cursor
                && (previous.row_extent == goal.row_extent
                    || self.chain_count_fit(state, &goal.used, &goal.row_extent)?)
                && self.chain_frame(
                    state,
                    &goal.rows,
                    &previous.rows,
                    &goal.used,
                    goal.layout.row,
                )?
                && self.chain_frame(
                    state,
                    &goal.buckets,
                    &previous.buckets,
                    &goal.slots,
                    goal.layout.bucket,
                )?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn chain_home(
        &mut self,
        state: &State,
        key: &Linear,
        slots: &Linear,
        home: &Linear,
    ) -> Check<bool> {
        if key.terms.is_empty() && slots.terms.is_empty() && key.constant >= 0 && slots.constant > 0
        {
            return self.equal_index(
                state,
                home,
                &Linear::constant(key.constant % slots.constant),
            );
        }
        let Some(operation) = self.integer_operations.get(home).cloned() else {
            return Ok(false);
        };
        Ok(self.chain_index_in(state, home, slots)?
            && operation.operator == Binary::Modulo
            && operation.width == 64
            && self.equal_index(state, &operation.left, key)?
            && self.equal_index(state, &operation.right, slots)?)
    }

    fn chain_field(
        &mut self,
        state: &State,
        origin: &SequencePoint,
        index: &Linear,
        element: Element,
        field: usize,
    ) -> Check<Option<Linear>> {
        let Some(words) = self.observed_record_point(state, origin.advance(index)?, element)?
        else {
            return Ok(None);
        };
        words
            .get(field)
            .map(|word| match word {
                super::Word::Integer(value) | super::Word::Unknown(value, _) => {
                    Ok(Some(value.clone()))
                }
                _ => Ok(None),
            })
            .unwrap_or(Ok(None))
    }

    fn chain_field_matches(
        &mut self,
        state: &State,
        field: Option<Linear>,
        value: &Linear,
    ) -> Check<bool> {
        match field {
            Some(field) => self.equal_index(state, &field, value),
            None => Ok(false),
        }
    }

    fn chain_same_field(
        &mut self,
        state: &State,
        before: &SequencePoint,
        after: &SequencePoint,
        index: &Linear,
        element: Element,
        field: usize,
    ) -> Check<bool> {
        let Some(before) = self.chain_field(state, before, index, element, field)? else {
            return Ok(false);
        };
        let after = self.chain_field(state, after, index, element, field)?;
        self.chain_field_matches(state, after, &before)
    }

    fn chain_frame_except(
        &mut self,
        state: &State,
        current: &SequencePoint,
        previous: &SequencePoint,
        length: &Linear,
        excluded: (&Linear, &Linear),
        element: Element,
    ) -> Check<bool> {
        let (low, high) = excluded;
        let one = Linear::constant(1);
        let inner = low.clone().add(one.clone())?;
        let end = high.clone().add(one.clone())?;
        Ok(self.chain_frame(state, current, previous, low, element)?
            && (self.equal_index(state, low, high)?
                || self.chain_frame(
                    state,
                    &current.advance(&inner)?,
                    &previous.advance(&inner)?,
                    &high.clone().sub(inner)?,
                    element,
                )?)
            && self.chain_frame(
                state,
                &current.advance(&end)?,
                &previous.advance(&end)?,
                &length.clone().sub(end)?,
                element,
            )?)
    }

    fn chain_prepend(
        &mut self,
        state: &State,
        prefix: &ChainFact,
        goal: &ChainFact,
        home: &Linear,
    ) -> Check<bool> {
        let row = &prefix.used;
        let layout = goal.layout;
        let Some(key) = self.chain_field(state, &goal.rows, row, layout.row, layout.key)? else {
            return Ok(false);
        };
        let home_is_row = self.equal_index(state, home, row)?;
        let head_index = if home_is_row { row } else { home };
        let head =
            self.chain_field(state, &goal.buckets, head_index, layout.bucket, layout.head)?;
        if !self.chain_home(state, &key, &goal.slots, home)?
            || !self.chain_field_matches(state, head, &goal.used)?
        {
            return Ok(false);
        }
        let excluded = if self
            .cache
            .search_implication(&state.facts, &row.clone().sub(home.clone())?)?
        {
            (home, row)
        } else if self
            .cache
            .search_implication(&state.facts, &home.clone().sub(row.clone())?)?
        {
            (row, home)
        } else {
            return Ok(false);
        };
        for before in &state.chains {
            self.step()?;
            if before.cursor.is_some()
                || before.or_empty
                || before.layout != layout
                || !self.equal_index(state, &before.used, row)?
                || !self.equal_index(state, &before.slots, &goal.slots)?
                || !self.chain_frame(state, &goal.rows, &before.rows, row, layout.row)?
                || !self.chain_frame_except(
                    state,
                    &goal.buckets,
                    &before.buckets,
                    &goal.slots,
                    excluded,
                    layout.bucket,
                )?
            {
                continue;
            }
            let Some(previous_head) =
                self.chain_field(state, &before.buckets, home, layout.bucket, layout.head)?
            else {
                continue;
            };
            let link = self.chain_field(state, &goal.buckets, row, layout.bucket, layout.next)?;
            if self.chain_field_matches(state, link, &previous_head)?
                && (home_is_row
                    || (self.chain_same_field(
                        state,
                        &before.buckets,
                        &goal.buckets,
                        row,
                        layout.bucket,
                        layout.head,
                    )? && self.chain_same_field(
                        state,
                        &before.buckets,
                        &goal.buckets,
                        home,
                        layout.bucket,
                        layout.next,
                    )?))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn chain_refresh(&mut self, state: &State, goal: &ChainFact, index: &Linear) -> Check<bool> {
        if !self.chain_index_in(state, index, &goal.used)? {
            return Ok(false);
        }
        for before in &state.chains {
            self.step()?;
            if before.cursor.is_none()
                && !before.or_empty
                && before.layout == goal.layout
                && self.equal_index(state, &before.used, &goal.used)?
                && self.equal_index(state, &before.slots, &goal.slots)?
                && self.chain_frame(
                    state,
                    &goal.buckets,
                    &before.buckets,
                    &goal.slots,
                    goal.layout.bucket,
                )?
                && self.chain_frame_except(
                    state,
                    &goal.rows,
                    &before.rows,
                    &goal.used,
                    (index, index),
                    goal.layout.row,
                )?
                && self.chain_same_field(
                    state,
                    &before.rows,
                    &goal.rows,
                    index,
                    goal.layout.row,
                    goal.layout.key,
                )?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
