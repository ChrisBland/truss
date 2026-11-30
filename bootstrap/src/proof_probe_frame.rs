// Copyright Bret Taylor

//! Transfer the prior quantified witnesses through a checked vacancy write.

use super::super::{Element, Prop, quantified::close_quantified_body};
use super::{
    Check, Checker, Comparison, Linear, LogicalBody, LogicalTerm, ObservedView, ProbeFact,
    ProbeWindow, SequenceSpan, State,
};
use crate::ir::Ty;

fn reachability_parts(claim: &LogicalBody) -> Option<(&LogicalBody, &LogicalTerm, &LogicalBody)> {
    let LogicalBody::Quantify {
        existential: false,
        body,
        ..
    } = claim
    else {
        return None;
    };
    let LogicalBody::And(valid, has_slot) = body.as_ref() else {
        return None;
    };
    let LogicalBody::Quantify {
        existential: true,
        extent,
        body: reached,
    } = has_slot.as_ref()
    else {
        return None;
    };
    Some((valid, extent, reached))
}

fn slot_value(ring: &ProbeWindow, at: LogicalTerm) -> LogicalTerm {
    LogicalTerm::Read {
        sequence: ObservedView::at(ring.point.clone(), ring.extent.clone()),
        index: Box::new(at),
        ty: Ty::Unsigned(64),
        projection: None,
    }
}

impl Checker<'_> {
    pub(super) fn retain_preexisting_markers(
        &mut self,
        state: &State,
        before: &ProbeFact,
        after: &ProbeFact,
        vacancy: &Linear,
    ) -> Check<bool> {
        // Placement has established an in-bounds vacancy in this ring.
        let previous = ProbeFact {
            allows_empty_ring: false,
            ..before.clone()
        };
        let old = previous
            .index_reachability()
            .ok_or("missing old index claim")?;
        let new = after
            .index_reachability()
            .ok_or("missing new index claim")?;
        let Some((admitted, ring_extent, old_reached)) = reachability_parts(&old) else {
            return Ok(false);
        };
        let Some((_, _, new_reached)) = reachability_parts(&new) else {
            return Ok(false);
        };
        let count = LogicalTerm::Free(after.initialized.clone());
        let Some((rows, ordinal)) = self.quantified_domain(state.clone(), &count, &[])? else {
            return Ok(true);
        };
        let vacant = LogicalBody::Compare(
            Comparison::Equal,
            slot_value(&before.buckets, LogicalTerm::Free(vacancy.clone())),
            LogicalTerm::Free(Linear::constant(0)),
        );
        for rows in self.assume_quantified(rows, &vacant, &[], true)? {
            for valid in self.assume_quantified(rows, admitted, &ordinal, true)? {
                let Some((slots, binders)) =
                    self.quantified_domain(valid, ring_extent, &ordinal)?
                else {
                    continue;
                };
                let old_witness = close_quantified_body(old_reached, &binders);
                let new_witness = close_quantified_body(new_reached, &binders);
                for previous in self.assume_quantified(slots, &old_witness, &[], true)? {
                    if !self.retain_marker_at(
                        previous,
                        before,
                        after,
                        vacancy,
                        &binders[1],
                        (&old_witness, &new_witness),
                    )? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    fn retain_marker_at(
        &mut self,
        state: State,
        before: &ProbeFact,
        after: &ProbeFact,
        vacancy: &Linear,
        position: &Linear,
        (old, new): (&LogicalBody, &LogicalBody),
    ) -> Check<bool> {
        let (LogicalBody::And(_, old_path), LogicalBody::And(new_marker, new_path)) = (old, new)
        else {
            return Ok(false);
        };
        let lanes = self.carry_positive_probe_lane(
            state,
            &before.buckets,
            &after.buckets,
            vacancy,
            position,
        )?;
        for witnessed in lanes {
            if !self.implies_closed_claim(&witnessed, new_marker)?
                || !self.retain_marker_path(
                    witnessed,
                    &before.buckets,
                    &after.buckets,
                    vacancy,
                    old_path,
                    new_path,
                )?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn retain_marker_path(
        &mut self,
        state: State,
        before: &ProbeWindow,
        after: &ProbeWindow,
        vacancy: &Linear,
        old_path: &LogicalBody,
        new_path: &LogicalBody,
    ) -> Check<bool> {
        let (
            LogicalBody::If(old_order, old_direct, old_wrap),
            LogicalBody::If(new_order, new_direct, new_wrap),
        ) = (old_path, new_path)
        else {
            return Ok(false);
        };
        let (LogicalBody::And(old_tail, old_head), LogicalBody::And(new_tail, new_head)) =
            (old_wrap.as_ref(), new_wrap.as_ref())
        else {
            return Ok(false);
        };
        let (
            LogicalBody::Compare(Comparison::GreaterEqual, _, old_home),
            LogicalBody::Compare(Comparison::GreaterEqual, _, new_home),
        ) = (old_order.as_ref(), new_order.as_ref())
        else {
            return Ok(false);
        };
        let mut witnessed = state;
        let old_home = self.eval_quantified_term(&mut witnessed, old_home, &[])?;
        let new_home = self.eval_quantified_term(&mut witnessed, new_home, &[])?;
        if !self.equal_index(&witnessed, &old_home, &new_home)?
            && !self.integer_operations_equal(&witnessed, &old_home, &new_home)?
        {
            return Ok(false);
        }
        let same_home = new_home.sub(old_home)?;
        witnessed.facts.push(same_home.clone());
        witnessed.facts.push(same_home.scale(-1)?);
        for direct in [true, false] {
            let ordered = if direct {
                *new_order.clone()
            } else {
                LogicalBody::If(
                    new_order.clone(),
                    Box::new(LogicalBody::Truth(false)),
                    Box::new(LogicalBody::Truth(true)),
                )
            };
            for path in self.assume_quantified(witnessed.clone(), old_order, &[], direct)? {
                if self
                    .cache
                    .search_implication(&path.facts, &Linear::constant(-1))?
                {
                    continue;
                }
                if !self.implies_closed_claim(&path, &ordered)? {
                    return Ok(false);
                }
                let direct_sections = [(old_direct.as_ref(), new_direct.as_ref())];
                let wrapped_sections = [
                    (old_tail.as_ref(), new_tail.as_ref()),
                    (old_head.as_ref(), new_head.as_ref()),
                ];
                let sections = if direct {
                    direct_sections.as_slice()
                } else {
                    wrapped_sections.as_slice()
                };
                for &(prior, current) in sections {
                    if !self.carry_occupied_probe_section(
                        &path, before, after, vacancy, prior, current,
                    )? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    fn carry_occupied_probe_section(
        &mut self,
        state: &State,
        before: &ProbeWindow,
        after: &ProbeWindow,
        vacancy: &Linear,
        prior: &LogicalBody,
        current: &LogicalBody,
    ) -> Check<bool> {
        let (
            LogicalBody::Quantify {
                existential: false,
                extent: old_extent,
                body: old_cells,
            },
            LogicalBody::Quantify {
                existential: false,
                extent: new_extent,
                body: new_cells,
            },
        ) = (prior, current)
        else {
            return Ok(false);
        };
        if !self.knows_quantified(state, prior) {
            return Ok(false);
        }
        let Some((mut samples, binders)) =
            self.quantified_domain(state.clone(), new_extent, &[])?
        else {
            return Ok(true);
        };
        let old_extent = self.eval_quantified_term(&mut samples, old_extent, &[])?;
        self.require_quantified_index(&samples, &binders[0], &old_extent)?;
        let LogicalBody::Compare(Comparison::Greater, LogicalTerm::Read { index, .. }, _) =
            old_cells.as_ref()
        else {
            return Ok(false);
        };
        let position = self.eval_quantified_term(&mut samples, index, &binders)?;
        let goal = close_quantified_body(new_cells, &binders);
        let LogicalBody::Compare(
            Comparison::Greater,
            selected @ LogicalTerm::Read {
                sequence,
                index,
                ty: Ty::Unsigned(64),
                projection: None,
            },
            _,
        ) = &goal
        else {
            return Ok(false);
        };
        if *sequence != ObservedView::at(after.point.clone(), after.extent.clone()) {
            return Ok(false);
        }
        let new_position = self.eval_quantified_term(&mut samples, index, &[])?;
        if !self.equal_index(&samples, &position, &new_position)? {
            return Ok(false);
        }
        for positive in self.assume_quantified(samples, old_cells, &binders, true)? {
            for mut framed in
                self.carry_positive_probe_lane(positive, before, after, vacancy, &position)?
            {
                let mapped = slot_value(after, LogicalTerm::Free(position.clone()));
                let mapped = self.eval_quantified_term(&mut framed, &mapped, &[])?;
                let actual = self.eval_quantified_term(&mut framed, selected, &[])?;
                let same = actual.sub(mapped)?;
                framed.facts.push(same.clone());
                framed.facts.push(same.scale(-1)?);
                if !self.implies_closed_claim(&framed, &goal)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn carry_positive_probe_lane(
        &mut self,
        state: State,
        before: &ProbeWindow,
        after: &ProbeWindow,
        vacancy: &Linear,
        position: &Linear,
    ) -> Check<Vec<State>> {
        let delta = position.clone().sub(vacancy.clone())?;
        let same_position = Prop::Compare(Comparison::Equal, delta.clone());
        let value = slot_value(before, LogicalTerm::Free(position.clone()));
        let zero = LogicalTerm::Free(Linear::constant(0));
        for at_vacancy in self.assume(state.clone(), &same_position, true)? {
            let vacant = LogicalBody::Compare(Comparison::Equal, value.clone(), zero.clone());
            for impossible in self.assume_quantified(at_vacancy, &vacant, &[], true)? {
                if !self
                    .cache
                    .search_implication(&impossible.facts, &Linear::constant(-1))?
                {
                    return Err("an earlier reachable lane cannot be the inserted vacancy".into());
                }
            }
        }
        let mut advanced = Vec::new();
        for side in [Comparison::Less, Comparison::Greater] {
            let aside = Prop::Compare(side, delta.clone());
            for mut path in self.assume(state.clone(), &aside, true)? {
                if self
                    .cache
                    .search_implication(&path.facts, &Linear::constant(-1))?
                {
                    continue;
                }
                let span = SequenceSpan {
                    start: after.point.advance(position)?,
                    count: Linear::constant(1),
                };
                if !self.aligned_frame_holds(
                    &path,
                    span,
                    before.point.version,
                    Element::Unsigned(64),
                )? {
                    return Err("index marker requires the exact untouched lane frame".into());
                }
                let prior = self.eval_quantified_term(&mut path, &value, &[])?;
                let target = slot_value(after, LogicalTerm::Free(position.clone()));
                let current = self.eval_quantified_term(&mut path, &target, &[])?;
                let equal = current.sub(prior)?;
                path.facts.push(equal.clone());
                path.facts.push(equal.scale(-1)?);
                advanced.push(path);
            }
        }
        Ok(advanced)
    }

    pub(super) fn retain_proof_after_row_refresh(
        &mut self,
        state: &State,
        before: &ProbeFact,
        after: &ProbeFact,
        edited: &Linear,
    ) -> Check<bool> {
        let model = |table: &ProbeFact| {
            if table.unique {
                Ok(table.row_uniqueness())
            } else {
                let strict = ProbeFact {
                    allows_empty_ring: false,
                    ..table.clone()
                };
                strict
                    .index_reachability()
                    .ok_or("missing index claim during row refresh")
            }
        };
        let old = model(before)?;
        let new = model(after)?;
        let (
            LogicalBody::Quantify {
                existential: false,
                body: previous,
                ..
            },
            LogicalBody::Quantify {
                existential: false,
                body: refreshed,
                ..
            },
        ) = (&old, &new)
        else {
            return Ok(false);
        };
        let count = LogicalTerm::Free(after.initialized.clone());
        let Some((scope, ordinal)) = self.quantified_domain(state.clone(), &count, &[])? else {
            return Ok(true);
        };
        for path in self.row_refresh_lanes(scope, before, after, edited, &ordinal[0])? {
            let retained = if after.unique {
                self.retain_refreshed_row_uniqueness(
                    path,
                    before,
                    after,
                    edited,
                    &ordinal,
                    (previous, refreshed),
                )?
            } else {
                self.equal_quantified_formula(path, previous, refreshed, &ordinal)?
            };
            if !retained {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn retain_refreshed_row_uniqueness(
        &mut self,
        state: State,
        before: &ProbeFact,
        after: &ProbeFact,
        edited: &Linear,
        ordinal: &[Linear],
        (previous, refreshed): (&LogicalBody, &LogicalBody),
    ) -> Check<bool> {
        let (LogicalBody::And(old_span, old_pairs), LogicalBody::And(new_span, new_pairs)) =
            (previous, refreshed)
        else {
            return Ok(false);
        };
        let (
            LogicalBody::Quantify {
                existential: false,
                body: old_pair,
                ..
            },
            LogicalBody::Quantify {
                existential: false,
                extent,
                body: new_pair,
            },
        ) = (old_pairs.as_ref(), new_pairs.as_ref())
        else {
            return Ok(false);
        };
        if !self.equal_quantified_formula(state.clone(), old_span, new_span, ordinal)? {
            return Ok(false);
        }
        for valid in self.assume_quantified(state, old_span, ordinal, true)? {
            let Some((pairs, binders)) = self.quantified_domain(valid, extent, ordinal)? else {
                continue;
            };
            for path in self.row_refresh_lanes(pairs, before, after, edited, &binders[1])? {
                if !self.equal_quantified_formula(path, old_pair, new_pair, &binders)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn row_refresh_lanes(
        &mut self,
        scope: State,
        before: &ProbeFact,
        after: &ProbeFact,
        edited: &Linear,
        row: &Linear,
    ) -> Check<Vec<State>> {
        let relative = row.clone().sub(edited.clone())?;
        let Ty::Aggregate { id, words } = after.row_type else {
            return Err("legacy row refresh needs a record view".into());
        };
        let mut preserved = Vec::new();
        for relation in [Comparison::Less, Comparison::Equal, Comparison::Greater] {
            let ordering = Prop::Compare(relation, relative.clone());
            for mut path in self.assume(scope.clone(), &ordering, true)? {
                if self
                    .cache
                    .search_implication(&path.facts, &Linear::constant(-1))?
                {
                    continue;
                }
                let old_row = before.rows.point.advance(row)?;
                let new_row = after.rows.point.advance(row)?;
                if relation != Comparison::Equal
                    && !self.aligned_frame_holds(
                        &path,
                        SequenceSpan {
                            start: new_row.clone(),
                            count: Linear::constant(1),
                        },
                        old_row.version,
                        Element::Record { id, words },
                    )?
                {
                    return Err("refreshed row needs a checked unchanged frame".into());
                }
                let old = self.read_record_point(&mut path, old_row, before.row_type)?;
                let new = self.read_record_point(&mut path, new_row, after.row_type)?;
                // At the edited row, refresh checked both fields explicitly.
                // Everywhere else the single-cell frame preserves every field.
                for field in after.row_fields {
                    let old = path.integer_word(old[field].clone(), Ty::Unsigned(64))?;
                    let new = path.integer_word(new[field].clone(), Ty::Unsigned(64))?;
                    let equal = new.sub(old)?;
                    path.facts.push(equal.clone());
                    path.facts.push(equal.scale(-1)?);
                }
                preserved.push(path);
            }
        }
        Ok(preserved)
    }
}
