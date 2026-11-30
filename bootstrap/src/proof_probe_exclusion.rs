// Copyright Bret Taylor

//! Check the stopped-probe compatibility theorem over typed proof facts.

use super::super::Prop;
use super::super::quantified::close_quantified_body;
use super::{
    Check, Checker, Comparison, Linear, LogicalBody, LogicalTerm, ProbeFact, ProbeQueryKind,
    ProbeWindow, State,
};

impl Checker<'_> {
    pub(super) fn prove_stopped_exclusion(
        &mut self,
        state: &State,
        goal: &ProbeFact,
        index: &ProbeFact,
        key: &ProbeWindow,
        hash: &Linear,
    ) -> Check<bool> {
        let row_count = LogicalTerm::Free(goal.rows.extent.clone());
        let Some((rows, ordinal)) = self.quantified_domain(state.clone(), &row_count, &[])? else {
            return Ok(true);
        };
        let row = goal.row_nonmatch(key);
        let LogicalBody::Or(_, span_or_mismatch) = &row else {
            return Ok(false);
        };
        let LogicalBody::Or(_, mismatch) = span_or_mismatch.as_ref() else {
            return Ok(false);
        };
        let mismatch = close_quantified_body(mismatch, &ordinal);
        let Some(LogicalBody::Quantify {
            existential: false,
            body,
            ..
        }) = index.index_reachability()
        else {
            return Ok(false);
        };
        let LogicalBody::And(admitted, reachable) = body.as_ref() else {
            return Ok(false);
        };
        let LogicalBody::Quantify {
            existential: true,
            extent,
            body: reached,
        } = reachable.as_ref()
        else {
            return Ok(false);
        };
        let impossible = Linear::constant(-1);
        for mut matched in self.assume_quantified(rows, &row, &ordinal, false)? {
            if self.cache.search_implication(&matched.facts, &impossible)? {
                continue;
            }
            if !self.record_byte_window_agreement(&mut matched, &mismatch)? {
                return Ok(false);
            }
            for signed in self.apply_historical_fingerprint(
                matched,
                key.point.clone(),
                key.extent.clone(),
                hash.clone(),
                true,
            )? {
                for valid in self.assume_quantified(signed, admitted, &ordinal, true)? {
                    let Some((slots, binders)) = self.quantified_domain(valid, extent, &ordinal)?
                    else {
                        continue;
                    };
                    for hit in self.assume_quantified(slots, reached, &binders, true)? {
                        if !self.exclude_reached_slot(hit, goal, &binders, reached)? {
                            return Ok(false);
                        }
                    }
                }
            }
        }
        Ok(true)
    }

    fn exclude_reached_slot(
        &mut self,
        mut state: State,
        goal: &ProbeFact,
        binders: &[Linear],
        reached: &LogicalBody,
    ) -> Check<bool> {
        let Some((_, home, ProbeQueryKind::Stopped)) = &goal.query else {
            return Ok(false);
        };
        let reached = close_quantified_body(reached, binders);
        let LogicalBody::And(_, path) = reached else {
            return Ok(false);
        };
        let LogicalBody::If(order, direct, wrapped) = path.as_ref() else {
            return Ok(false);
        };
        let LogicalBody::Compare(Comparison::GreaterEqual, _, home_model) = order.as_ref() else {
            return Ok(false);
        };
        let LogicalBody::And(tail_slots, head_slots) = wrapped.as_ref() else {
            return Ok(false);
        };
        let modeled = self.eval_quantified_term(&mut state, home_model, &[])?;
        if !self.equal_index(&state, &modeled, home)?
            && !self.integer_operations_equal(&state, &modeled, home)?
        {
            return Ok(false);
        }
        let same = modeled.sub(home.clone())?;
        state.facts.push(same.clone());
        state.facts.push(same.scale(-1)?);
        let Some(slot) = binders.last() else {
            return Ok(false);
        };
        let tail = goal.buckets.extent.clone().sub(home.clone())?;
        let displacement = slot.clone().sub(home.clone())?;
        let relative_order = Prop::Compare(Comparison::GreaterEqual, displacement.clone());
        let Some(LogicalBody::And(rejection, stop)) = goal.cyclic_rejection() else {
            return Ok(false);
        };
        self.admit_closed_claim(&mut state, *rejection.clone())?;
        let impossible = Linear::constant(-1);

        for unwrapped in [true, false] {
            for positioned in self.assume(state.clone(), &relative_order, unwrapped)? {
                let distance = if unwrapped {
                    displacement.clone()
                } else {
                    tail.clone().add(slot.clone())?
                };
                let difference = distance.clone().sub(goal.initialized.clone())?;
                for relation in [Comparison::Less, Comparison::Equal, Comparison::Greater] {
                    let relation_prop = Prop::Compare(relation, difference.clone());
                    for path in self.assume(positioned.clone(), &relation_prop, true)? {
                        if self.cache.search_implication(&path.facts, &impossible)? {
                            continue;
                        }
                        let outcomes = if relation == Comparison::Less {
                            self.instantiate_probe_universal(path, &rejection, distance.clone())?
                        } else {
                            self.closed_after_probe_stop(
                                path,
                                (&goal.initialized, &stop),
                                unwrapped,
                                &[direct, tail_slots, head_slots],
                                &tail,
                                relation == Comparison::Greater,
                            )?
                        };
                        for opposite in outcomes {
                            if !self
                                .cache
                                .search_implication(&opposite.facts, &impossible)?
                            {
                                return Ok(false);
                            }
                        }
                    }
                }
            }
        }
        Ok(true)
    }

    fn closed_after_probe_stop(
        &mut self,
        state: State,
        (seen, stop): (&Linear, &LogicalBody),
        unwrapped: bool,
        [direct, tail_slots, head_slots]: &[&LogicalBody; 3],
        tail: &Linear,
        strictly_after: bool,
    ) -> Check<Vec<State>> {
        let stopped = self.assume_quantified(state, stop, &[], true)?;
        if !strictly_after {
            return Ok(stopped);
        }
        let mut paths = Vec::new();
        for state in stopped {
            if unwrapped {
                paths.extend(self.instantiate_probe_universal(state, direct, seen.clone())?);
                continue;
            }
            let in_tail = Prop::Compare(Comparison::Less, seen.clone().sub(tail.clone())?);
            for path in self.assume(state.clone(), &in_tail, true)? {
                paths.extend(self.instantiate_probe_universal(path, tail_slots, seen.clone())?);
            }
            let head = seen.clone().sub(tail.clone())?;
            for path in self.assume(state, &in_tail, false)? {
                paths.extend(self.instantiate_probe_universal(path, head_slots, head.clone())?);
            }
        }
        Ok(paths)
    }

    fn instantiate_probe_universal(
        &mut self,
        mut state: State,
        universal: &LogicalBody,
        index: Linear,
    ) -> Check<Vec<State>> {
        if self
            .cache
            .search_implication(&state.facts, &Linear::constant(-1))?
        {
            return Ok(Vec::new());
        }
        let LogicalBody::Quantify {
            existential: false,
            extent,
            body,
        } = universal
        else {
            return Err("expected a checked universal probe fact".into());
        };
        if !self.knows_quantified(&state, universal) {
            return Err("cannot instantiate an unavailable probe hypothesis".into());
        }
        let extent = self.eval_quantified_term(&mut state, extent, &[])?;
        self.require_quantified_index(&state, &index, &extent)?;
        self.assume_quantified(state, body, &[index], true)
    }
}
