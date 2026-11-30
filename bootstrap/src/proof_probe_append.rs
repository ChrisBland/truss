// Copyright Bret Taylor

//! Check the bounded uniqueness witnesses of an admitted legacy word append.

use super::super::{Prop, quantified::close_quantified_body};
use super::{
    Check, Checker, Comparison, Linear, LogicalBody, LogicalTerm, ObservedView, ProbeFact,
    ProbeWindow, RangeEquality, SequenceSpan, State, WORD,
};
use crate::ir::{Element, Ty};

struct WordAppendClaims<'a> {
    previous: Option<(&'a ProbeFact, &'a LogicalBody)>,
    current: &'a ProbeFact,
    key: &'a ProbeWindow,
    valid_span: &'a LogicalBody,
    earlier_pairs: &'a LogicalBody,
}

fn universal(claim: &LogicalBody) -> Option<(&LogicalTerm, &LogicalBody)> {
    let LogicalBody::Quantify {
        existential: false,
        extent,
        body,
    } = claim
    else {
        return None;
    };
    Some((extent, body))
}

fn unique_row(claim: &LogicalBody) -> Option<(&LogicalBody, &LogicalBody)> {
    let (_, body) = universal(claim)?;
    let LogicalBody::And(valid, pairs) = body else {
        return None;
    };
    Some((valid, pairs))
}

fn denied(claim: &LogicalBody) -> LogicalBody {
    LogicalBody::If(
        Box::new(claim.clone()),
        Box::new(LogicalBody::Truth(false)),
        Box::new(LogicalBody::Truth(true)),
    )
}

impl Checker<'_> {
    pub(super) fn prove_appended_word_uniqueness(
        &mut self,
        state: &State,
        previous: Option<&ProbeFact>,
        current: &ProbeFact,
        key: &ProbeWindow,
        count: &Linear,
    ) -> Check<bool> {
        let after = current.row_uniqueness();
        let Some((extent, _)) = universal(&after) else {
            return Ok(false);
        };
        let Some((valid, pairs)) = unique_row(&after) else {
            return Ok(false);
        };
        let Some((scope, ordinal)) = self.quantified_domain(state.clone(), extent, &[])? else {
            return Ok(true);
        };
        let row = &ordinal[0];
        let earlier = Prop::Compare(Comparison::Less, row.clone().sub(count.clone())?);
        let before = previous.map(ProbeFact::row_uniqueness);
        let claims = WordAppendClaims {
            previous: previous.zip(before.as_ref()),
            current,
            key,
            valid_span: valid,
            earlier_pairs: pairs,
        };
        for retained in self.assume(scope.clone(), &earlier, true)? {
            if self
                .cache
                .search_implication(&retained.facts, &Linear::constant(-1))?
            {
                continue;
            }
            let Some((previous, before)) = claims.previous else {
                return Ok(false);
            };
            let Some((old_valid, _)) = unique_row(before) else {
                return Ok(false);
            };
            self.require_quantified_index(&retained, row, &previous.initialized)?;
            let mut retained = retained;
            if !self.carry_word_row(&mut retained, previous, current, row)? {
                return Ok(false);
            }
            for admitted in self.assume_quantified(retained, old_valid, &ordinal, true)? {
                if !self.prove_word_append_row(admitted, &claims, &ordinal, false)? {
                    return Ok(false);
                }
            }
        }

        for mut appended in self.assume(scope, &earlier, false)? {
            if self
                .cache
                .search_implication(&appended.facts, &Linear::constant(-1))?
            {
                continue;
            }
            if !self.equal_index(&appended, row, count)? {
                return Ok(false);
            }
            // Reuse the checked field observations at the concrete append index.
            self.add_word_append_equality(&mut appended, row.clone(), count.clone())?;
            if !self.prove_word_append_row(appended, &claims, &ordinal, true)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn prove_word_append_row(
        &mut self,
        state: State,
        claims: &WordAppendClaims<'_>,
        ordinal: &[Linear],
        appended: bool,
    ) -> Check<bool> {
        let WordAppendClaims {
            previous,
            current,
            key,
            valid_span: valid,
            earlier_pairs: pairs,
        } = *claims;
        if !self.implies_closed_claim(&state, &close_quantified_body(valid, ordinal))? {
            return Ok(false);
        }
        let Some((extent, pair)) = universal(pairs) else {
            return Ok(false);
        };
        let LogicalBody::If(guard, target, default) = pair else {
            return Ok(false);
        };
        if !matches!(default.as_ref(), LogicalBody::Truth(true)) {
            return Ok(false);
        }
        for valid_row in self.assume_quantified(state, valid, ordinal, true)? {
            let Some((pair_scope, indices)) = self.quantified_domain(valid_row, extent, ordinal)?
            else {
                continue;
            };
            for mut compared in self.assume_quantified(pair_scope, guard, &indices, true)? {
                if self
                    .cache
                    .search_implication(&compared.facts, &Linear::constant(-1))?
                {
                    continue;
                }
                let Some((previous, before)) = previous else {
                    return Ok(false);
                };
                self.require_quantified_index(&compared, &indices[1], &previous.initialized)?;
                if !self.carry_word_row(&mut compared, previous, current, &indices[1])? {
                    return Ok(false);
                }
                let Some((old_valid, old_pairs)) = unique_row(before) else {
                    return Ok(false);
                };
                let earlier = &indices[1..2];
                for previous_valid in self.assume_quantified(compared, old_valid, earlier, true)? {
                    let kept = if appended {
                        let rejection = previous.row_nonmatch(key);
                        let LogicalBody::Or(length, tail) = &rejection else {
                            return Ok(false);
                        };
                        let LogicalBody::Or(span, mismatch) = tail.as_ref() else {
                            return Ok(false);
                        };
                        let invalid = LogicalBody::Or(length.clone(), span.clone());
                        if !self.implies_closed_claim(
                            &previous_valid,
                            &denied(&close_quantified_body(&invalid, earlier)),
                        )? {
                            return Ok(false);
                        }
                        self.carry_word_mismatch(
                            previous_valid,
                            mismatch,
                            earlier,
                            target,
                            &indices,
                            true,
                        )?
                    } else {
                        let Some((_, old_pair)) = universal(old_pairs) else {
                            return Ok(false);
                        };
                        let LogicalBody::If(old_guard, mismatch, _) = old_pair else {
                            return Ok(false);
                        };
                        if !self.implies_closed_claim(
                            &previous_valid,
                            &close_quantified_body(old_guard, &indices),
                        )? {
                            return Ok(false);
                        }
                        self.carry_word_mismatch(
                            previous_valid,
                            mismatch,
                            &indices,
                            target,
                            &indices,
                            false,
                        )?
                    };
                    if !kept {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    fn carry_word_row(
        &mut self,
        state: &mut State,
        previous: &ProbeFact,
        current: &ProbeFact,
        row: &Linear,
    ) -> Check<bool> {
        let Ty::Aggregate { id, words } = current.row_type else {
            return Ok(false);
        };
        let old = previous.rows.point.advance(row)?;
        let new = current.rows.point.advance(row)?;
        if old != new
            && (!self.equal_index(state, &old.index, &new.index)?
                || !self.aligned_frame_holds(
                    state,
                    SequenceSpan {
                        start: new,
                        count: Linear::constant(1),
                    },
                    old.version,
                    Element::Record { id, words },
                )?)
        {
            return Ok(false);
        }
        let selected = |rows: &ProbeWindow, field| LogicalTerm::Read {
            sequence: ObservedView::at(rows.point.clone(), rows.extent.clone()),
            index: Box::new(LogicalTerm::Free(row.clone())),
            ty: WORD,
            projection: Some((current.row_type, field)),
        };
        for field in current.row_fields {
            let old = self.eval_quantified_term(state, &selected(&previous.rows, field), &[])?;
            let new = self.eval_quantified_term(state, &selected(&current.rows, field), &[])?;
            self.add_word_append_equality(state, new, old)?;
        }
        Ok(true)
    }

    fn carry_word_mismatch(
        &mut self,
        state: State,
        prior: &LogicalBody,
        prior_rows: &[Linear],
        target: &LogicalBody,
        target_rows: &[Linear],
        reversed: bool,
    ) -> Check<bool> {
        let (
            LogicalBody::Quantify {
                existential: true,
                extent: before,
                body: was,
            },
            LogicalBody::Quantify {
                existential: true,
                extent: after,
                body: now,
            },
        ) = (prior, target)
        else {
            return Ok(false);
        };
        let Some((scope, prior_binders)) = self.quantified_domain(state, before, prior_rows)?
        else {
            // A checked existential over the old empty window is contradictory.
            return Ok(true);
        };
        let witness = prior_binders.last().ok_or("missing checked byte witness")?;
        let mut target_binders = target_rows.to_vec();
        target_binders.push(witness.clone());
        let LogicalBody::Compare(Comparison::NotEqual, left, right) = was.as_ref() else {
            return Ok(false);
        };
        let goal = close_quantified_body(now, &target_binders);
        let LogicalBody::Compare(Comparison::NotEqual, target_left, target_right) = &goal else {
            return Ok(false);
        };
        let (left, right) = if reversed {
            (right, left)
        } else {
            (left, right)
        };
        for mut differing in self.assume_quantified(scope, was, &prior_binders, true)? {
            let new_extent = self.eval_quantified_term(&mut differing, after, target_rows)?;
            self.require_quantified_index(&differing, witness, &new_extent)?;
            if !self.carry_word_byte(&mut differing, left, &prior_binders, target_left)?
                || !self.carry_word_byte(&mut differing, right, &prior_binders, target_right)?
                || !self.implies_closed_claim(&differing, &goal)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn carry_word_byte(
        &mut self,
        state: &mut State,
        before: &LogicalTerm,
        binders: &[Linear],
        after: &LogicalTerm,
    ) -> Check<bool> {
        let (
            LogicalTerm::Read {
                sequence: old,
                index: source,
                ty: Ty::Unsigned(8),
                projection: None,
            },
            LogicalTerm::Read {
                sequence: new,
                index: target,
                ty: Ty::Unsigned(8),
                projection: None,
            },
        ) = (before, after)
        else {
            return Ok(false);
        };
        let (old, _) = old.parts();
        let (new, _) = new.parts();
        let offset = self.eval_quantified_term(state, source, binders)?;
        let position = self.eval_quantified_term(state, target, &[])?;
        let source = old.advance(&offset)?;
        let destination = new.advance(&position)?;
        let same = source == destination
            || self.equal_index(state, &source.index, &destination.index)?
                && self.aligned_frame_holds(
                    state,
                    SequenceSpan {
                        start: destination.clone(),
                        count: Linear::constant(1),
                    },
                    source.version,
                    Element::Unsigned(8),
                )?
            || self.range_holds(
                state,
                &RangeEquality::bytes(destination, source, Linear::constant(1)),
            )?;
        if !same {
            return Ok(false);
        }
        let old = self.eval_quantified_term(state, before, binders)?;
        let new = self.eval_quantified_term(state, after, &[])?;
        self.add_word_append_equality(state, new, old)?;
        Ok(true)
    }

    fn add_word_append_equality(
        &self,
        state: &mut State,
        left: Linear,
        right: Linear,
    ) -> Check<()> {
        if left != right {
            let equal = left.sub(right)?;
            state.facts.push(equal.clone());
            state.facts.push(equal.scale(-1)?);
        }
        Ok(())
    }
}
