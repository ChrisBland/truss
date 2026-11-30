// Copyright Bret Taylor

//! Absence of a literal byte pattern in a versioned byte window.

use crate::ir::Ty;

use super::block_history::HistoryMessage;
use super::{ByteParts, ByteWindow, Check, Checker, Linear, SequencePoint, State, Term};

#[derive(Debug)]
pub(crate) struct BytePatternSpec {
    pub(crate) view: ByteParts,
    pub(crate) pattern: Vec<u8>,
    pub(crate) witness: Option<BytePatternWitness>,
}

#[derive(Debug)]
pub(crate) struct BytePatternWitness {
    pub(crate) offset: Term,
    pub(crate) contents: ByteWindow,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct BytePatternFact {
    view: HistoryMessage,
    count: Linear,
    pattern: Vec<u8>,
}

impl Checker<'_> {
    pub(super) fn apply_byte_pattern(
        &mut self,
        mut state: State,
        spec: &BytePatternSpec,
        assume: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let Some(first) =
            self.history_transcript_window(&mut state, &spec.view.first, assume, old)?
        else {
            return Ok(if assume { vec![] } else { vec![state] });
        };
        let mut count = first.count.clone();
        let mut suffix = None;
        if let Some(last) = &spec.view.last {
            let Some(last) = self.history_transcript_window(&mut state, last, assume, old)? else {
                return Ok(if assume { vec![] } else { vec![state] });
            };
            suffix = Some((count.clone(), last.start));
            count = count.add(last.count)?;
        }
        let target = BytePatternFact {
            view: HistoryMessage {
                start: first.start,
                suffix,
            },
            count,
            pattern: spec.pattern.clone(),
        };
        if let Some(witness) = &spec.witness {
            if assume {
                return Err("byte pattern conflict is a standalone assertion".into());
            }
            let start = self.proof_term(&mut state, &witness.offset, old)?;
            if self.checked_pattern_conflict(&mut state, &target, &start, &witness.contents, old)? {
                return Ok(vec![]);
            }
            return Ok(vec![state]);
        }
        if assume {
            if !state.byte_patterns.contains(&target) {
                if state.byte_patterns.len() >= 64 {
                    return Err("byte pattern fact budget exhausted".into());
                }
                state.byte_patterns.push(target);
            }
            return Ok(vec![state]);
        }

        let width = target.pattern.len() as i128;
        let short = Linear::constant(width - 1).sub(target.count.clone())?;
        if self.cache.search_implication(&state.facts, &short)?
            || self.known_absent_pattern(&state, &target, &target.count)?
        {
            return Ok(vec![]);
        }
        // When the window is short, there is no possible occurrence.
        let Some(mut state) = state.add_fact(target.count.clone().sub(Linear::constant(width))?)
        else {
            return Ok(vec![]);
        };
        let previous = target.count.clone().sub(Linear::constant(1))?;
        let short = Linear::constant(width - 1).sub(previous.clone())?;
        if !self.cache.search_implication(&state.facts, &short)?
            && !self.known_absent_pattern(&state, &target, &previous)?
        {
            return Ok(vec![state]);
        }

        // All other candidates end inside the earlier window.
        let origin = target.count.clone().sub(Linear::constant(width))?;
        for (offset, expected) in target.pattern.iter().copied().enumerate() {
            let at = origin.clone().add(Linear::constant(offset as i128))?;
            let Some(point) = self.pattern_point(&state, &target.view, &at)? else {
                continue;
            };
            let value = self.read_versioned_point(&mut state, point, Ty::Unsigned(8))?;
            let expected = i128::from(expected);
            let lower = Linear::constant(expected - 1).sub(value.clone())?;
            let higher = value.sub(Linear::constant(expected + 1))?;
            if self.cache.search_implication(&state.facts, &lower)?
                || self.cache.search_implication(&state.facts, &higher)?
            {
                return Ok(vec![]);
            }
        }
        Ok(vec![state])
    }

    fn checked_pattern_conflict(
        &mut self,
        state: &mut State,
        target: &BytePatternFact,
        start: &Linear,
        contents: &ByteWindow,
        old: bool,
    ) -> Check<bool> {
        let width = Linear::constant(target.pattern.len() as i128);
        let needed = start.clone().add(width.clone())?;
        let available = target.count.clone().sub(needed)?;
        if !self.cache.search_implication(&state.facts, start)?
            || !self.cache.search_implication(&state.facts, &available)?
            || !self.known_absent_pattern(state, target, &target.count)?
        {
            return Ok(false);
        }
        let Some(matched) = self.history_transcript_window(state, contents, false, old)? else {
            return Ok(false);
        };
        if !self.equal_index(state, &matched.count, &width)? {
            return Ok(false);
        }
        let literal = HistoryMessage {
            start: matched.start,
            suffix: None,
        };
        if !self.history_windows_equal(
            state,
            (&target.view, start),
            (&literal, &Linear::constant(0)),
            width,
        )? {
            return Ok(false);
        }
        for (offset, expected) in target.pattern.iter().copied().enumerate() {
            let point = literal.start.advance(&Linear::constant(offset as i128))?;
            let value = self.read_versioned_point(state, point, Ty::Unsigned(8))?;
            let delta = value.sub(Linear::constant(i128::from(expected)))?;
            if !self.cache.search_implication(&state.facts, &delta)?
                || !self
                    .cache
                    .search_implication(&state.facts, &delta.scale(-1)?)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn pattern_point(
        &mut self,
        state: &State,
        view: &HistoryMessage,
        at: &Linear,
    ) -> Check<Option<SequencePoint>> {
        let Some((split, tail)) = &view.suffix else {
            return Ok(Some(view.start.advance(at)?));
        };
        let in_tail = at.clone().sub(split.clone())?;
        if self.cache.search_implication(&state.facts, &in_tail)? {
            return Ok(Some(tail.advance(&in_tail)?));
        }
        let in_first = in_tail.scale(-1)?.sub(Linear::constant(1))?;
        if self.cache.search_implication(&state.facts, &in_first)? {
            return Ok(Some(view.start.advance(at)?));
        }
        Ok(None)
    }

    fn known_absent_pattern(
        &mut self,
        state: &State,
        target: &BytePatternFact,
        count: &Linear,
    ) -> Check<bool> {
        let zero = Linear::constant(0);
        for known in &state.byte_patterns {
            if known.pattern != target.pattern {
                continue;
            }
            let extra = known.count.clone().sub(count.clone())?;
            if self.cache.search_implication(&state.facts, &extra)?
                && self.history_windows_equal(
                    state,
                    (&known.view, &zero),
                    (&target.view, &zero),
                    count.clone(),
                )?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
