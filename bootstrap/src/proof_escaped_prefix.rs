// Copyright Bret Taylor

//! Versioned byte ranges that end on an escape boundary without a delimiter.

use crate::ir::Ty;

use super::{
    Check, Checker, Comparison, Linear, PrefixProjection, PrefixRhs, PrefixSpec, SequencePoint,
    State, Term,
};

#[derive(Debug)]
pub(crate) struct EscapedPrefixSpec {
    pub local: usize,
    pub start: Term,
    pub end: Term,
    pub delimiter: u8,
    pub escape: u8,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct EscapedPrefixFact {
    start: SequencePoint,
    end: SequencePoint,
    delimiter: u8,
    escape: u8,
}

impl Checker<'_> {
    pub(super) fn apply_escaped_prefix(
        &mut self,
        mut state: State,
        spec: &EscapedPrefixSpec,
        assume: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let start = self.proof_term(&mut state, &spec.start, old)?;
        let end = self.proof_term(&mut state, &spec.end, old)?;
        let view = state.local_at(spec.local, old)?.sequence_view()?;
        let count = end.sub(start.clone())?;
        let last = start.clone().add(count.clone())?;
        for bound in [start.clone(), count.clone(), view.length.clone().sub(last)?] {
            if assume {
                let Some(next) = state.add_fact(bound) else {
                    return Ok(vec![]);
                };
                state = next;
            } else if !self.cache.implies(&state.facts, &bound)? {
                return Ok(vec![state]);
            }
        }
        let Some(point) = state.sequence_point(&view, start, old)? else {
            return Ok(vec![state]);
        };
        let fact = EscapedPrefixFact {
            end: point.advance(&count)?,
            start: point,
            delimiter: spec.delimiter,
            escape: spec.escape,
        };
        if assume {
            if !state.escaped_prefixes.contains(&fact) {
                if state.escaped_prefixes.len() >= 64 {
                    return Err("escaped prefix fact budget exhausted".into());
                }
                state.escaped_prefixes.push(fact);
            }
            return Ok(vec![state]);
        }
        if self.escape_term_equal(&state, &count, &Linear::constant(0))?
            || self.known_escape_prefix(&state, &fact)?
        {
            return Ok(vec![]);
        }
        if self.escape_term_equal(&state, &count, &Linear::constant(2))? {
            let first = self.proof_term(
                &mut state,
                &Term::Index {
                    local: spec.local,
                    index: Box::new(spec.start.clone()),
                    ty: Ty::Unsigned(8),
                },
                old,
            )?;
            if self.escape_term_equal(&state, &first, &Linear::constant(i128::from(spec.escape)))? {
                return Ok(vec![]);
            }
        }
        // A plain run introduces no delimiter and leaves the escape state ready.
        for excluded in [spec.delimiter, spec.escape] {
            let prefix = PrefixSpec {
                local: spec.local,
                storage_offset: None,
                entry: old,
                bound: Term::Subtract(Box::new(spec.end.clone()), Box::new(spec.start.clone())),
                shift: Some(Box::new(spec.start.clone())),
                projection: PrefixProjection::Integer(Ty::Unsigned(8)),
                comparison: Comparison::NotEqual,
                rhs: PrefixRhs::Fixed(Term::Constant(i128::from(excluded))),
                lower: None,
                excluded: None,
                mask: None,
                witness: None,
            };
            if !self
                .apply_prefix(state.clone(), &prefix, false, old)?
                .is_empty()
            {
                return Ok(vec![state]);
            }
        }
        Ok(vec![])
    }

    fn known_escape_prefix(&mut self, state: &State, target: &EscapedPrefixFact) -> Check<bool> {
        let matching = |fact: &&EscapedPrefixFact| {
            fact.start.version == target.start.version
                && fact.delimiter == target.delimiter
                && fact.escape == target.escape
        };
        for left in state.escaped_prefixes.iter().filter(matching) {
            if !self.escape_term_equal(state, &left.start.index, &target.start.index)? {
                continue;
            }
            if self.escape_term_equal(state, &left.end.index, &target.end.index)? {
                return Ok(true);
            }
            for right in state.escaped_prefixes.iter().filter(matching) {
                if self.escape_term_equal(state, &left.end.index, &right.start.index)?
                    && self.escape_term_equal(state, &right.end.index, &target.end.index)?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn escape_term_equal(&mut self, state: &State, left: &Linear, right: &Linear) -> Check<bool> {
        if left == right {
            return Ok(true);
        }
        let delta = left.clone().sub(right.clone())?;
        let reverse = delta.clone().scale(-1)?;
        Ok(self.cache.search_implication(&state.facts, &delta)?
            && self.cache.search_implication(&state.facts, &reverse)?)
    }
}
