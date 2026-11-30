// Copyright Bret Taylor

//! Permutation evidence for fully observed copyable elements and key–payload pairs.

use super::{
    Check, Checker, Comparison, Predicate, PrefixProjection, Prop, Sequence, SequencePoint,
    SequenceSpan, State, Term,
};
use crate::{
    ir::{Element, Ty},
    linear::Linear,
};

const MAX_PAIR_CHANGES: usize = 128;

#[derive(Debug)]
pub(crate) struct PairSpec {
    pub keys: Option<usize>,
    pub values: usize,
    pub value_element: Element,
    pub value_fields: Vec<(usize, Ty)>,
    pub swap: Option<[Term; 2]>,
}

#[derive(Clone, PartialEq, Eq)]
struct PairWindow {
    keys: SequencePoint,
    values: SequencePoint,
    extent: Linear,
}

impl PairWindow {
    fn single(lane: &SequencePoint, extent: Linear) -> Self {
        Self {
            keys: lane.clone(),
            values: lane.clone(),
            extent,
        }
    }

    fn project(&self, first: bool) -> Self {
        let lane = if first { &self.keys } else { &self.values };
        Self::single(lane, self.extent.clone())
    }

    fn is_single(&self) -> bool {
        self.keys == self.values
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct PairChange {
    before: PairWindow,
    after: PairWindow,
}

impl PairChange {
    fn project(&self, first: bool) -> Self {
        Self {
            before: self.before.project(first),
            after: self.after.project(first),
        }
    }

    pub(super) fn changes_version_to(&self, version: usize) -> bool {
        self.after.keys.version == version || self.after.values.version == version
    }
}

#[derive(Debug)]
pub(crate) struct PairSumSpec {
    pub keys: usize,
    pub values: usize,
    pub record: Element,
    pub field: (usize, Ty),
    pub bound: Term,
    pub total: Term,
    pub witness: Option<Term>,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct PairSumFact {
    window: PairWindow,
    record: Element,
    field: (usize, Ty),
    bound: Linear,
    total: Linear,
}

impl PairSumFact {
    pub(super) fn origins_for_row_field(
        &self,
        version: usize,
        record: Ty,
        field: (usize, Ty),
    ) -> Option<(&SequencePoint, &SequencePoint, &Linear)> {
        (self.window.values.version == version && self.record.ty() == record && self.field == field)
            .then_some((&self.window.keys, &self.window.values, &self.bound))
    }
}

impl Checker<'_> {
    pub(super) fn apply_pairs(
        &mut self,
        mut state: State,
        spec: &PairSpec,
        truth: bool,
    ) -> Check<Vec<State>> {
        let key_local = spec.keys.unwrap_or(spec.values);
        let keys = state.local_at(key_local, false)?.sequence_view()?;
        let values = state.local_at(spec.values, false)?.sequence_view()?;
        let old_keys = state.local_at(key_local, true)?.sequence_view()?;
        let old_values = state.local_at(spec.values, true)?.sequence_view()?;
        if keys.length != old_keys.length
            || values.length != old_values.length
            || keys.stable != old_keys.stable
            || values.stable != old_values.stable
        {
            return Ok(vec![state]);
        }
        let length_difference = keys.length.clone().sub(values.length.clone())?;
        if !truth
            && (!self.cache.implies(&state.facts, &length_difference)?
                || !self
                    .cache
                    .implies(&state.facts, &length_difference.clone().scale(-1)?)?)
        {
            return Ok(vec![state]);
        }
        let equal_extent = Prop::Compare(Comparison::Equal, length_difference);
        let zero = Linear::constant(0);
        let (Some(before_keys), Some(before_values), Some(after_keys), Some(after_values)) = (
            state.sequence_point(&old_keys, zero.clone(), true)?,
            state.sequence_point(&old_values, zero.clone(), true)?,
            state.sequence_point(&keys, zero.clone(), false)?,
            state.sequence_point(&values, zero, false)?,
        ) else {
            return Ok(vec![state]);
        };
        let change = PairChange {
            before: PairWindow {
                keys: before_keys,
                values: before_values,
                extent: keys.length.clone(),
            },
            after: PairWindow {
                keys: after_keys,
                values: after_values,
                extent: keys.length,
            },
        };
        if truth {
            if change.before != change.after && !state.pair_changes.contains(&change) {
                if state.pair_changes.len() == MAX_PAIR_CHANGES {
                    return Err("paired permutation fact budget exhausted".into());
                }
                state.pair_changes.push(change);
            }
            return self.assume(state, &equal_extent, true);
        }

        if let Some([first, second]) = &spec.swap {
            let key = spec
                .keys
                .filter(|&local| local != spec.values)
                .map(|local| (local, Element::Unsigned(64), &[][..]));
            let values = (
                spec.values,
                spec.value_element,
                spec.value_fields.as_slice(),
            );
            for (local, element, fields) in key.into_iter().chain([values]) {
                let invalid = self.apply_sequence_frame(
                    state.clone(),
                    local,
                    first,
                    Some(second),
                    element,
                    false,
                )?;
                if !invalid.is_empty() {
                    return Ok(invalid);
                }
                if fields.is_empty() {
                    self.prove_swapped_pair_lane(
                        &state,
                        local,
                        PrefixProjection::Integer(element.ty()),
                        first,
                        second,
                    )?;
                } else {
                    for &(offset, ty) in fields {
                        self.prove_swapped_pair_lane(
                            &state,
                            local,
                            PrefixProjection::Record {
                                record: element.ty(),
                                offset,
                                ty,
                            },
                            first,
                            second,
                        )?;
                    }
                }
            }
            return Ok(vec![]);
        }

        let key_type = spec
            .keys
            .map_or(spec.value_element, |_| Element::Unsigned(64));
        let established = self.pair_reachable(&state, &change.before, &change.after)?
            || self.lift_pair(
                &state,
                &change.before,
                &change.after,
                [key_type, spec.value_element],
            )?;
        Ok(if established { vec![] } else { vec![state] })
    }

    fn pair_reachable(
        &mut self,
        state: &State,
        before: &PairWindow,
        after: &PairWindow,
    ) -> Check<bool> {
        let mut reachable = vec![before.clone()];
        let mut index = 0;
        while index < reachable.len() {
            if &reachable[index] == after {
                return Ok(true);
            }
            for edge in &state.pair_changes {
                self.step()?;
                if edge.before == reachable[index] && !reachable.contains(&edge.after) {
                    reachable.push(edge.after.clone());
                }
            }
            index += 1;
        }
        Ok(false)
    }

    pub(super) fn single_permutation_reaches(
        &mut self,
        state: &State,
        from: SequenceSpan,
        version: usize,
        element: Element,
    ) -> Check<bool> {
        let destination = SequencePoint {
            version,
            index: from.start.index.clone(),
        };
        let before = PairWindow::single(&from.start, from.count.clone());
        let after = PairWindow::single(&destination, from.count);
        self.lift_pair(state, &before, &after, [element; 2])
    }

    pub(super) fn single_permutation_steps(
        &mut self,
        state: &State,
        from: &SequenceSpan,
        version: usize,
        element: Element,
    ) -> Check<Vec<SequenceSpan>> {
        let before = PairWindow::single(&from.start, from.count.clone());
        let destination = SequencePoint {
            version,
            index: from.start.index.clone(),
        };
        let after = PairWindow::single(&destination, from.count.clone());
        let mut spans = Vec::new();
        for edge in &state.pair_changes {
            if !edge.changes_version_to(version) {
                continue;
            }
            let projected;
            let candidates = if edge.before.is_single() && edge.after.is_single() {
                std::slice::from_ref(edge)
            } else {
                projected = [edge.project(true), edge.project(false)];
                &projected[..]
            };
            for candidate in candidates {
                if self.lift_pair_edge(state, &before, candidate, [element; 2])?
                    == Some(after.clone())
                {
                    spans.push(SequenceSpan {
                        start: candidate.before.keys.clone(),
                        count: candidate.before.extent.clone(),
                    });
                }
            }
        }
        Ok(spans)
    }

    // Lift a subview edge when it covers the same relative positions in both
    // lanes and the preceding and following elements are unchanged.
    fn lift_pair(
        &mut self,
        state: &State,
        before: &PairWindow,
        after: &PairWindow,
        elements: [Element; 2],
    ) -> Check<bool> {
        if before.extent != after.extent {
            return Ok(false);
        }
        let mut reached = vec![before.clone()];
        let mut cursor = 0;
        while cursor < reached.len() {
            let current = reached[cursor].clone();
            if &current == after {
                return Ok(true);
            }
            for edge in &state.pair_changes {
                self.step()?;
                let projected;
                let candidates = if current.is_single()
                    && (!edge.before.is_single() || !edge.after.is_single())
                {
                    projected = [edge.project(true), edge.project(false)];
                    &projected[..]
                } else {
                    std::slice::from_ref(edge)
                };
                for candidate in candidates {
                    if let Some(next) = self.lift_pair_edge(state, &current, candidate, elements)?
                        && !reached.contains(&next)
                    {
                        reached.push(next);
                    }
                }
            }
            cursor += 1;
        }
        Ok(false)
    }

    fn lift_pair_edge(
        &mut self,
        state: &State,
        current: &PairWindow,
        edge: &PairChange,
        [key_type, value_type]: [Element; 2],
    ) -> Check<Option<PairWindow>> {
        if edge.before.keys.version != current.keys.version
            || edge.before.values.version != current.values.version
            || edge.after.keys.index != edge.before.keys.index
            || edge.after.values.index != edge.before.values.index
            || edge.before.extent != edge.after.extent
        {
            return Ok(None);
        }
        let next = PairWindow {
            keys: SequencePoint {
                version: edge.after.keys.version,
                index: current.keys.index.clone(),
            },
            values: SequencePoint {
                version: edge.after.values.version,
                index: current.values.index.clone(),
            },
            extent: current.extent.clone(),
        };
        let lead = edge
            .before
            .keys
            .index
            .clone()
            .sub(current.keys.index.clone())?;
        let value_lead = edge
            .before
            .values
            .index
            .clone()
            .sub(current.values.index.clone())?;
        let interior = &edge.before.extent;
        let interior_end = lead.clone().add(interior.clone())?;
        let tail = current.extent.clone().sub(interior_end.clone())?;
        if lead != value_lead
            || !self.cache.search_implication(&state.facts, &lead)?
            || !self.cache.search_implication(&state.facts, interior)?
            || !self.cache.search_implication(&state.facts, &tail)?
        {
            return Ok(None);
        }
        let lanes = [
            (&current.keys, &next.keys, key_type),
            (&current.values, &next.values, value_type),
        ];
        let count = if current.is_single() && next.is_single() {
            1
        } else {
            2
        };
        for &(before, after, element) in &lanes[..count] {
            if !self.pair_frame_holds(
                state,
                after.clone(),
                before.clone(),
                lead.clone(),
                element,
            )? || !self.pair_frame_holds(
                state,
                after.advance(&interior_end)?,
                before.advance(&interior_end)?,
                tail.clone(),
                element,
            )? {
                return Ok(None);
            }
        }
        Ok(Some(next))
    }

    pub(super) fn apply_pair_sum(
        &mut self,
        mut state: State,
        spec: &PairSumSpec,
        truth: bool,
    ) -> Check<Vec<State>> {
        let keys = state.local(spec.keys)?.sequence_view()?;
        let rows = state.local(spec.values)?.sequence_view()?;
        let bound = self.proof_term(&mut state, &spec.bound, false)?;
        let total = self.proof_term(&mut state, &spec.total, false)?;
        let zero = Linear::constant(0);
        let one = Linear::constant(1);
        let (Some(key_origin), Some(row_origin)) = (
            state.sequence_point(&keys, zero.clone(), false)?,
            state.sequence_point(&rows, zero.clone(), false)?,
        ) else {
            return Ok(vec![state]);
        };
        let goal = PairSumFact {
            window: PairWindow {
                keys: key_origin,
                values: row_origin,
                extent: keys.length.clone(),
            },
            record: spec.record,
            field: spec.field,
            bound: bound.clone(),
            total: total.clone(),
        };
        let bounds = Prop::And(
            Box::new(Prop::Compare(Comparison::GreaterEqual, bound.clone())),
            Box::new(Prop::And(
                Box::new(Prop::Compare(
                    Comparison::LessEqual,
                    bound.clone().sub(keys.length.clone())?,
                )),
                Box::new(Prop::Compare(
                    Comparison::LessEqual,
                    bound.clone().sub(rows.length.clone())?,
                )),
            )),
        );
        let witness = spec
            .witness
            .as_ref()
            .map(|index| self.proof_term(&mut state, index, false))
            .transpose()?;
        if !truth {
            if !self.cache.implies(&state.facts, &bound)?
                || !self
                    .cache
                    .implies(&state.facts, &keys.length.clone().sub(bound.clone())?)?
                || !self
                    .cache
                    .implies(&state.facts, &rows.length.clone().sub(bound.clone())?)?
            {
                return Ok(vec![state]);
            }
            if let Some(index) = &witness
                && (!self.cache.implies(&state.facts, index)?
                    || !self.cache.implies(
                        &state.facts,
                        &bound.clone().sub(index.clone())?.sub(one.clone())?,
                    )?)
            {
                return Ok(vec![state]);
            }
            if self.pair_sum_holds(&mut state, &goal, &keys, &rows)? {
                return Ok(vec![]);
            }
            return Ok(vec![state]);
        }
        let paths = self.assume(state, &bounds, true)?;
        let mut output = Vec::new();
        for mut path in paths {
            if let Some(index) = &witness {
                let lower = Prop::Compare(Comparison::GreaterEqual, index.clone());
                let upper = Prop::Compare(Comparison::Less, index.clone().sub(bound.clone())?);
                let limits = Prop::And(Box::new(lower), Box::new(upper));
                for mut bounded in self.assume(path, &limits, true)? {
                    let value = self.pair_sum_value(&mut bounded, &goal, &keys, &rows, index)?;
                    let equality = Prop::Compare(Comparison::Equal, value.sub(total.clone())?);
                    output.extend(self.assume(bounded, &equality, true)?);
                }
            } else {
                if !path.pair_sums.contains(&goal) {
                    if path.pair_sums.len() == MAX_PAIR_CHANGES {
                        return Err("paired sum fact budget exhausted".into());
                    }
                    path.pair_sums.push(goal.clone());
                }
                output.push(path);
            }
        }
        Ok(output)
    }

    fn pair_sum_holds(
        &mut self,
        state: &mut State,
        goal: &PairSumFact,
        keys: &Sequence,
        rows: &Sequence,
    ) -> Check<bool> {
        let zero = Linear::constant(0);
        let one = Linear::constant(1);
        if self.equal_index(state, &goal.bound, &zero)? {
            return Ok(true);
        }
        for known in state.pair_sums.clone() {
            self.step()?;
            if known.record != goal.record
                || known.field != goal.field
                || !self.equal_index(state, &known.total, &goal.total)?
            {
                continue;
            }
            let covered = self
                .cache
                .search_implication(&state.facts, &known.bound.clone().sub(goal.bound.clone())?)?;
            if covered
                && self.equal_index(state, &known.bound, &known.window.extent)?
                && (self.pair_reachable(state, &known.window, &goal.window)?
                    || self.lift_pair(
                        state,
                        &known.window,
                        &goal.window,
                        [Element::Unsigned(64), goal.record],
                    )?)
            {
                return Ok(true);
            }
            let extended =
                self.equal_index(state, &known.bound.clone().add(one.clone())?, &goal.bound)?;
            if !covered && !extended {
                continue;
            }
            let prefix = if covered { &goal.bound } else { &known.bound };
            if !self.pair_frame_holds(
                state,
                goal.window.keys.clone(),
                known.window.keys.clone(),
                prefix.clone(),
                Element::Unsigned(64),
            )? || !self.pair_frame_holds(
                state,
                goal.window.values.clone(),
                known.window.values.clone(),
                prefix.clone(),
                goal.record,
            )? {
                continue;
            }
            if covered {
                return Ok(true);
            }
            let value = self.pair_sum_value(state, goal, keys, rows, &known.bound)?;
            if self.equal_index(state, &value, &goal.total)? {
                return Ok(true);
            }
        }
        if self.equal_index(state, &goal.bound, &one)? {
            let value = self.pair_sum_value(state, goal, keys, rows, &zero)?;
            return self.equal_index(state, &value, &goal.total);
        }
        Ok(false)
    }

    fn pair_sum_value(
        &mut self,
        state: &mut State,
        spec: &PairSumFact,
        keys: &Sequence,
        rows: &Sequence,
        index: &Linear,
    ) -> Check<Linear> {
        let key = self.read_sequence(state, keys, index.clone(), Ty::Unsigned(64), false)?;
        let fields =
            self.read_record_sequence(state, rows, index.clone(), spec.record.ty(), false)?;
        let row = state.integer_word(fields[spec.field.0].clone(), spec.field.1)?;
        Ok(key.add(row)?)
    }

    fn prove_swapped_pair_lane(
        &mut self,
        state: &State,
        local: usize,
        projection: PrefixProjection,
        first: &Term,
        second: &Term,
    ) -> Check<()> {
        for (written, source) in [(first, second), (second, first)] {
            let index = Box::new(written.clone());
            let current = match projection {
                PrefixProjection::Integer(ty) => Term::Index { local, index, ty },
                PrefixProjection::Record { record, offset, ty } => Term::RecordIndex {
                    local,
                    storage_offset: None,
                    index,
                    record,
                    offset,
                    ty,
                },
                _ => return Err("invalid paired payload projection".into()),
            };
            let comparison = Predicate::Compare(
                Comparison::Equal,
                current,
                Term::EntryIndex {
                    storage: None,
                    local,
                    index: Box::new(source.clone()),
                    projection,
                },
            );
            let invalid = self.assume_predicate(state.clone(), &comparison, false, false)?;
            self.require_impossible(
                invalid,
                super::Code::Unestablished,
                "paired swap endpoint is not established",
            )?;
        }
        Ok(())
    }
}
