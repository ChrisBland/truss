// Copyright Bret Taylor

//! Symbolic contents of byte windows and initialized storage.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::{Check, Checker, ProofSequence, ProofStorage, Sequence, State, Term, Value, Word};
use crate::{
    diagnostic::Diagnostic,
    ir::{Element, Expr, ExprKind, Ty},
    linear::Linear,
};

const MAX_RANGE_FACTS: usize = 128;
const MAX_BYTE_JOIN_CUTS: usize = 8;
// Optional eager observations may use at most one quarter of the self-hosted
// sequence table's 64 slots. Larger or already busy proofs use ordinary reads.
pub(super) const EAGER_LITERAL_READS: usize = 16;

pub(super) type SequenceVersions = BTreeMap<usize, usize>;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct SequencePoint {
    pub(super) version: usize,
    pub(super) index: Linear,
}

#[derive(Clone)]
pub(super) struct SequenceSpan {
    pub(super) start: SequencePoint,
    pub(super) count: Linear,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct RangeEquality {
    pub(super) kind: RangeKind,
    pub(super) destination: SequencePoint,
    pub(super) source: SequencePoint,
    pub(super) count: Linear,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RangeKind {
    Bytes,
    CapturedBytes,
    Elements(Element),
    PreservedElements(Element),
    MappedElements(usize),
    Allocation(Element),
}

pub(super) struct RangeProof<const N: usize> {
    pub(super) equality: Option<RangeEquality>,
    pub(super) bounds: [(Linear, &'static str); N],
}

struct Window {
    point: Option<SequencePoint>,
    start: Linear,
    remaining: Linear,
}

impl SequencePoint {
    pub(super) fn advance(&self, count: &Linear) -> Check<Self> {
        Ok(Self {
            version: self.version,
            index: self.index.clone().add(count.clone())?,
        })
    }
}

impl RangeEquality {
    pub(super) fn bytes(destination: SequencePoint, source: SequencePoint, count: Linear) -> Self {
        Self {
            kind: RangeKind::Bytes,
            destination,
            source,
            count,
        }
    }

    pub(super) fn captured(
        destination: SequencePoint,
        source: SequencePoint,
        count: Linear,
    ) -> Self {
        Self {
            kind: RangeKind::CapturedBytes,
            destination,
            source,
            count,
        }
    }

    fn orientations(&self) -> [Self; 2] {
        [
            self.clone(),
            Self {
                kind: self.kind,
                destination: self.source.clone(),
                source: self.destination.clone(),
                count: self.count.clone(),
            },
        ]
    }
}

impl State {
    pub(super) fn add_range(&mut self, range: RangeEquality) -> Check<()> {
        if self.ranges.contains(&range) {
            return Ok(());
        }
        if self.ranges.len() == MAX_RANGE_FACTS {
            return Err("sequence proof fact budget exhausted".into());
        }
        self.ranges.push(range);
        Ok(())
    }

    pub(super) fn sequence_point(
        &self,
        view: &Sequence,
        index: Linear,
        old: bool,
    ) -> Check<Option<SequencePoint>> {
        let Some((root, offset)) = &view.stable else {
            return Ok(None);
        };
        let versions = if old {
            &self
                .entry
                .as_ref()
                .ok_or("proof entry snapshot is unavailable")?
                .versions
        } else {
            &self.versions
        };
        Ok(Some(SequencePoint {
            version: *versions.get(root).unwrap_or(root),
            index: offset.clone().add(index)?,
        }))
    }

    pub(super) fn storage_owner(
        &mut self,
        place: ProofStorage,
        element: Element,
    ) -> Check<super::InitializedStorage> {
        let value = if let Some(offset) = place.offset {
            let words = (offset..offset + 3)
                .map(|offset| self.field_word(place.local, offset, place.old))
                .collect::<Check<Vec<_>>>()?;
            self.unpack(words, Ty::Storage { element })?
        } else {
            self.local_at(place.local, place.old)?
        };
        value.storage()
    }
}

impl Checker<'_> {
    pub(super) fn sequence_version(&mut self) -> usize {
        let version = self.next_sequence_version;
        self.next_sequence_version += 1;
        version
    }

    pub(super) fn fresh_sequence(&mut self, length: Linear) -> Value {
        Value::Sequence(Sequence {
            length,
            stable: Some((self.sequence_version(), Linear::constant(0))),
        })
    }

    pub(super) fn observe_integer_literal_array(
        &mut self,
        ty: Ty,
        elements: &[Expr],
    ) -> Option<Value> {
        let bits = ty.integer_bits()?;
        let count = elements.len();
        if count == 0
            || count > EAGER_LITERAL_READS
            || self.sequence_reads.len() + count > EAGER_LITERAL_READS
            || self
                .sequence_reads
                .values()
                .map(BTreeMap::len)
                .sum::<usize>()
                + count
                > EAGER_LITERAL_READS
        {
            return None;
        }
        let values = elements
            .iter()
            .map(|element| match element.kind {
                ExprKind::Number(raw) => ty.decode_integer(raw),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let version = self.sequence_version();
        let signed = matches!(ty, Ty::Signed(_));
        let reads = values
            .into_iter()
            .enumerate()
            .map(|(index, value)| {
                (
                    (Linear::constant(index as i128), bits, signed),
                    Linear::constant(value),
                )
            })
            .collect();
        self.sequence_reads.insert(version, reads);
        Some(Value::Sequence(Sequence {
            length: Linear::constant(count as i128),
            stable: Some((version, Linear::constant(0))),
        }))
    }

    pub(super) fn read_sequence(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: Linear,
        ty: Ty,
        old: bool,
    ) -> Check<Linear> {
        let Some(point) = state.sequence_point(view, index, old)? else {
            return self.fresh_integer(state, ty);
        };
        self.read_versioned_point(state, point, ty)
    }

    pub(super) fn read_versioned_point(
        &mut self,
        state: &mut State,
        mut point: SequencePoint,
        ty: Ty,
    ) -> Check<Linear> {
        let bits = ty.integer_bits().ok_or("invalid proof sequence element")?;
        let signed = matches!(ty, Ty::Signed(_));
        let element = if signed {
            Element::Signed(bits)
        } else {
            Element::Unsigned(bits)
        };
        loop {
            let key = (point.index.clone(), bits, signed);
            if let Some(value) = self
                .sequence_reads
                .get(&point.version)
                .and_then(|reads| reads.get(&key))
            {
                let (min, max) = ty.integer_range().ok_or("invalid proof sequence element")?;
                state.interval(value, min, max)?;
                if self.scalar_read_congruence() {
                    state.observed_index_versions.insert(point.version);
                }
                return Ok(value.clone());
            }
            if let Some(previous) = self.preserved_point(state, &point, element)? {
                point = previous;
            } else if let Some(version) = self.disjoint_parent(state, &point)? {
                point.version = version;
            } else {
                break;
            }
        }
        let value = self.fresh_integer(state, ty)?;
        if self.scalar_read_congruence() {
            state.observed_index_versions.insert(point.version);
        }
        self.sequence_reads
            .entry(point.version)
            .or_default()
            .insert((point.index.clone(), bits, signed), value.clone());
        if ty == Ty::Unsigned(8) {
            self.sequence_origins.insert(value.clone(), point);
        }
        Ok(value)
    }

    pub(super) fn observed_heap_point(
        &mut self,
        state: &State,
        mut point: SequencePoint,
    ) -> Check<Option<Linear>> {
        loop {
            if let Some(value) = self
                .sequence_reads
                .get(&point.version)
                .and_then(|reads| reads.get(&(point.index.clone(), 64, false)))
            {
                return Ok(Some(value.clone()));
            }
            if let Some(previous) = self.preserved_point(state, &point, Element::Unsigned(64))? {
                point = previous;
            } else if let Some(version) = self.disjoint_parent(state, &point)? {
                point.version = version;
            } else {
                return Ok(None);
            }
        }
    }

    pub(super) fn observed_record_point(
        &mut self,
        state: &State,
        mut point: SequencePoint,
        record: Element,
    ) -> Check<Option<Vec<Word>>> {
        loop {
            if let Some(value) = self
                .record_reads
                .get(&point.version)
                .and_then(|reads| reads.get(&point.index))
            {
                return Ok(Some(value.clone()));
            }
            if let Some(previous) = self.preserved_point(state, &point, record)? {
                point = previous;
            } else if let Some(version) = self.disjoint_parent(state, &point)? {
                point.version = version;
            } else {
                return Ok(None);
            }
        }
    }

    pub(super) fn read_projected_storage_point(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: Linear,
        ty: Ty,
        old: bool,
    ) -> Check<Linear> {
        if let Some(point) = state.sequence_point(view, index.clone(), old)?
            && let Some(value) = self.observed_storage_point(state, &point, ty)?
        {
            let (min, max) = ty.integer_range().ok_or("invalid proof sequence element")?;
            state.interval(&value, min, max)?;
            return Ok(value);
        }
        self.read_sequence(state, view, index, ty, old)
    }

    pub(super) fn observed_storage_point(
        &mut self,
        state: &State,
        point: &SequencePoint,
        ty: Ty,
    ) -> Check<Option<Linear>> {
        let Some(reads) = self.sequence_reads.get(&point.version) else {
            return Ok(None);
        };
        let bits = ty.integer_bits().ok_or("invalid proof sequence element")?;
        let signed = matches!(ty, Ty::Signed(_));
        if let Some(value) = reads.get(&(point.index.clone(), bits, signed)) {
            return Ok(Some(value.clone()));
        }
        let observations: Vec<_> = reads
            .iter()
            .filter(|((_, width, sign), _)| *width == bits && *sign == signed)
            .map(|((index, _, _), value)| (index.clone(), value.clone()))
            .collect();
        for (observed_index, value) in observations {
            if self.equal_index(state, &point.index, &observed_index)? {
                return Ok(Some(value));
            }
        }
        Ok(None)
    }

    pub(super) fn forget_sequence(&mut self, state: &mut State, view: &Sequence) {
        if let Some((root, _)) = view.stable {
            state.versions.insert(root, self.sequence_version());
        }
    }

    pub(super) fn read_record_sequence(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: Linear,
        ty: Ty,
        old: bool,
    ) -> Check<Vec<Word>> {
        let Some(point) = state.sequence_point(view, index, old)? else {
            return Ok(self.unknown_words(ty.words()));
        };
        self.read_record_point(state, point, ty)
    }

    pub(super) fn read_record_point(
        &mut self,
        state: &mut State,
        mut point: SequencePoint,
        ty: Ty,
    ) -> Check<Vec<Word>> {
        let Ty::Aggregate { id, words } = ty else {
            return Err("invalid copyable record sequence element".into());
        };
        // The ordinary path keeps the receipt order. The retry follows
        // a preserved frame before reusing a cached read from another path.
        let element = Element::Record { id, words };
        loop {
            if self.prune_infeasible
                && let Some(previous) = self.preserved_point(state, &point, element)?
            {
                point = previous;
                continue;
            }
            if let Some(words) = self
                .record_reads
                .get(&point.version)
                .and_then(|reads| reads.get(&point.index))
            {
                if !self.prune_infeasible && !self.saw_record_frame {
                    self.saw_record_frame = state.ranges.iter().any(|frame| {
                        frame.kind == RangeKind::PreservedElements(element)
                            && ((frame.destination.version == point.version
                                && frame.source.version < point.version)
                                || (frame.source.version == point.version
                                    && frame.destination.version < point.version))
                    });
                }
                state.observed_index_versions.insert(point.version);
                return Ok(words.clone());
            }
            if !self.prune_infeasible
                && let Some(previous) = self.preserved_point(state, &point, element)?
            {
                point = previous;
                continue;
            }
            let Some(version) = self.disjoint_parent(state, &point)? else {
                break;
            };
            point.version = version;
        }
        state.observed_index_versions.insert(point.version);
        let words = self.unknown_words(ty.words());
        self.record_reads
            .entry(point.version)
            .or_default()
            .insert(point.index, words.clone());
        Ok(words)
    }

    pub(super) fn index_read_equalities(&self, mut path: State) -> Check<Option<State>> {
        if !path.observed_index_versions.iter().any(|version| {
            self.record_reads
                .get(version)
                .is_some_and(|reads| reads.len() > 1)
                || self.scalar_read_congruence()
                    && self
                        .sequence_reads
                        .get(version)
                        .is_some_and(|reads| reads.len() > 1)
        }) {
            return Ok(Some(path));
        }
        let facts: BTreeSet<_> = path.facts.iter().collect();
        let mut offsets = Vec::new();
        for &fact in &facts {
            if fact.terms.is_empty() {
                continue;
            }
            let Ok(opposite) = fact.clone().scale(-1) else {
                continue;
            };
            if fact > &opposite && facts.contains(&opposite) {
                offsets.push(fact.clone());
            }
        }
        // The observation cache also contains snapshots from sibling paths.
        // Only versions reached by this path can supply equality facts.
        for &version in &path.observed_index_versions.clone() {
            let Some(reads) = self
                .record_reads
                .get(&version)
                .filter(|reads| reads.len() > 1)
            else {
                continue;
            };
            for offset in &offsets {
                for (left_index, left_row) in reads {
                    let Ok(right_index) = left_index.clone().add(offset.clone()) else {
                        continue;
                    };
                    let Some(right_row) = reads.get(&right_index) else {
                        continue;
                    };
                    for (left, right) in left_row.iter().zip(right_row) {
                        let (
                            Word::Integer(left) | Word::Unknown(left, _),
                            Word::Integer(right) | Word::Unknown(right, _),
                        ) = (left, right)
                        else {
                            continue;
                        };
                        if left == right {
                            continue;
                        }
                        let difference = left.clone().sub(right.clone())?;
                        let opposite = difference.clone().scale(-1)?;
                        let Some(next) =
                            path.add_fact(difference).and_then(|p| p.add_fact(opposite))
                        else {
                            return Ok(None);
                        };
                        path = next;
                    }
                }
            }
        }
        if self.scalar_read_congruence() {
            for &version in &path.observed_index_versions.clone() {
                let Some(reads) = self.sequence_reads.get(&version) else {
                    continue;
                };
                for offset in &offsets {
                    for ((index, width, signed), left) in reads {
                        let Ok(other) = index.clone().add(offset.clone()) else {
                            continue;
                        };
                        let Some(right) = reads.get(&(other, *width, *signed)) else {
                            continue;
                        };
                        if left == right {
                            continue;
                        }
                        let difference = left.clone().sub(right.clone())?;
                        let opposite = difference.clone().scale(-1)?;
                        let Some(next) =
                            path.add_fact(difference).and_then(|p| p.add_fact(opposite))
                        else {
                            return Ok(None);
                        };
                        path = next;
                    }
                }
            }
        }
        Ok(Some(path))
    }

    // Resolve against the earlier version on this path. Do not publish the
    // alias globally because the disjointness can depend on branch facts.
    fn disjoint_parent(&mut self, state: &State, point: &SequencePoint) -> Check<Option<usize>> {
        let Some(write) = self.sequence_writes.get(&point.version).cloned() else {
            return Ok(None);
        };
        self.step()?;
        let disjoint = self.disjoint_span(state, &point.index, &Linear::constant(1), &write)?;
        Ok(disjoint.then_some(write.start.version))
    }

    pub(super) fn write_record_sequence(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: Linear,
        words: Vec<Word>,
    ) -> Check<()> {
        if let Some(point) =
            self.invalidate_sequence_span(state, view, index, Linear::constant(1))?
        {
            state.observed_index_versions.insert(point.version);
            self.record_reads
                .entry(point.version)
                .or_default()
                .insert(point.index, words);
        }
        Ok(())
    }

    pub(super) fn write_sequence(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: Linear,
        value: &Linear,
        ty: Ty,
    ) -> Check<()> {
        if ty != Ty::Unsigned(8) && !self.tracks_reads {
            self.forget_sequence(state, view);
            return Ok(());
        }
        let bits = ty.integer_bits().ok_or("invalid stored sequence element")?;
        let signed = matches!(ty, Ty::Signed(_));
        let Some(before) = state.sequence_point(view, index.clone(), false)? else {
            return Ok(());
        };
        let previous = if self.tracks_reads {
            self.sequence_reads
                .get(&before.version)
                .and_then(|reads| reads.get(&(before.index.clone(), bits, signed)))
                .cloned()
        } else {
            None
        };
        let count = Linear::constant(1);
        let destination = if previous
            .is_some_and(|previous| self.equal_index(state, &previous, value).unwrap_or(false))
        {
            // Keep the version without adding path-dependent observations to it.
            before
        } else {
            let destination = self
                .invalidate_sequence_span(state, view, index, count.clone())?
                .expect("versioned sequence storage");
            if self.tracks_reads {
                self.sequence_reads
                    .entry(destination.version)
                    .or_default()
                    .insert((destination.index.clone(), bits, signed), value.clone());
            }
            destination
        };
        if ty == Ty::Unsigned(8)
            && let Some(source) = self.sequence_origins.get(value)
        {
            state.add_range(RangeEquality {
                kind: RangeKind::Bytes,
                destination,
                source: source.clone(),
                count,
            })?;
        }
        Ok(())
    }

    pub(super) fn write_initialized_element(
        &mut self,
        state: &mut State,
        view: &Sequence,
        at: Linear,
        ty: Ty,
        value: &Linear,
    ) -> Check<()> {
        self.write_sequence(state, view, at.clone(), value, ty)?;
        if !self.tracks_reads
            && let Some(point) = state.sequence_point(view, at, false)?
        {
            let bits = ty
                .integer_bits()
                .ok_or("invalid initialized sequence element")?;
            self.sequence_reads
                .entry(point.version)
                .or_default()
                .insert(
                    (point.index, bits, matches!(ty, Ty::Signed(_))),
                    value.clone(),
                );
        }
        Ok(())
    }

    pub(super) fn write_sequence_window(
        &mut self,
        state: &mut State,
        view: &Sequence,
    ) -> Check<()> {
        self.invalidate_sequence_span(state, view, Linear::constant(0), view.length.clone())?;
        Ok(())
    }

    pub(super) fn write_initialized_owner(
        &mut self,
        state: &mut State,
        view: &Sequence,
        at: Linear,
    ) -> Check<()> {
        self.invalidate_sequence_span(state, view, at, Linear::constant(1))?;
        Ok(())
    }

    pub(super) fn append_storage_prefix(
        &mut self,
        state: &mut State,
        input: &Sequence,
        output: &Sequence,
        element: Element,
    ) -> Check<()> {
        let track_bytes = element == Element::Unsigned(8);
        let track_elements = self.function.proof.tracks_storage_contents;
        if !track_bytes && !track_elements {
            self.forget_sequence(state, output);
            return Ok(());
        }
        let zero = Linear::constant(0);
        let source = state.sequence_point(input, zero.clone(), false)?;
        let previous = state.sequence_point(output, zero.clone(), false)?;
        let appended = self.invalidate_sequence_span(
            state,
            output,
            output.length.clone(),
            input.length.clone(),
        )?;
        let current = state.sequence_point(output, zero, false)?;
        let kinds = [
            track_bytes.then_some(RangeKind::Bytes),
            track_elements.then_some(RangeKind::Elements(element)),
        ];
        for kind in kinds.into_iter().flatten() {
            if let (Some(previous), Some(current)) = (&previous, &current) {
                state.add_range(RangeEquality {
                    kind,
                    destination: current.clone(),
                    source: previous.clone(),
                    count: output.length.clone(),
                })?;
            }
            if let (Some(destination), Some(source)) = (&appended, &source) {
                state.add_range(RangeEquality {
                    kind,
                    destination: destination.clone(),
                    source: source.clone(),
                    count: input.length.clone(),
                })?;
            }
        }
        Ok(())
    }

    fn invalidate_sequence_span(
        &mut self,
        state: &mut State,
        view: &Sequence,
        index: Linear,
        count: Linear,
    ) -> Check<Option<SequencePoint>> {
        let Some(previous) = state.sequence_point(view, index.clone(), false)? else {
            return Ok(None);
        };
        self.forget_sequence(state, view);
        let next = state
            .sequence_point(view, index, false)?
            .expect("versioned sequence storage");
        let written = SequenceSpan {
            start: previous,
            count,
        };
        if self.tracks_reads
            && let Some(reads) = self.sequence_reads.get(&written.start.version).cloned()
        {
            let one = Linear::constant(1);
            for ((index, bits, signed), value) in reads {
                self.step()?;
                let mut point = SequencePoint {
                    version: written.start.version,
                    index,
                };
                if self.preserve_endpoint(state, &mut point, &one, &written, next.version)? {
                    self.sequence_reads
                        .entry(next.version)
                        .or_default()
                        .insert((point.index, bits, signed), value);
                }
            }
        }
        // Coverage also needs already observed record values on unaffected rows.
        if self.tracks_records
            && state.has_prefix_at_version(written.start.version)
            && let Some(reads) = self.record_reads.get(&written.start.version).cloned()
        {
            for (index, value) in reads {
                self.step()?;
                if self.disjoint_span(state, &index, &Linear::constant(1), &written)? {
                    self.record_reads
                        .entry(next.version)
                        .or_default()
                        .insert(index, value);
                }
            }
        }
        if self.tracks_records || self.tracks_reads {
            self.sequence_writes.insert(next.version, written.clone());
        }
        self.preserve_prefixes_after_write(state, &written, next.version)?;
        let mut preserved = Vec::new();
        for range in &state.ranges {
            // Allocation roots and capture definitions are independent of later writes.
            if matches!(
                range.kind,
                RangeKind::Allocation(_) | RangeKind::CapturedBytes
            ) {
                continue;
            }
            if range.destination.version != written.start.version
                && range.source.version != written.start.version
            {
                continue;
            }
            let mut migrated = range.clone();
            if self.preserve_endpoint(
                state,
                &mut migrated.destination,
                &range.count,
                &written,
                next.version,
            )? && self.preserve_endpoint(
                state,
                &mut migrated.source,
                &range.count,
                &written,
                next.version,
            )? {
                // A reflexive fact for a disjoint window relates the new
                // storage contents to the old version after the write.
                if range.destination == range.source {
                    migrated.source = range.source.clone();
                }
                preserved.push(migrated);
            }
        }
        for range in preserved {
            state.add_range(range)?;
        }
        Ok(Some(next))
    }

    fn preserve_endpoint(
        &mut self,
        state: &State,
        endpoint: &mut SequencePoint,
        count: &Linear,
        written: &SequenceSpan,
        version: usize,
    ) -> Check<bool> {
        if endpoint.version != written.start.version {
            return Ok(true);
        }
        if self.disjoint_span(state, &endpoint.index, count, written)? {
            endpoint.version = version;
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn disjoint_span(
        &mut self,
        state: &State,
        start: &Linear,
        count: &Linear,
        written: &SequenceSpan,
    ) -> Check<bool> {
        let before = start
            .clone()
            .sub(written.start.index.clone())?
            .sub(written.count.clone())?;
        let after = written
            .start
            .index
            .clone()
            .sub(start.clone())?
            .sub(count.clone())?;
        Ok(self.cache.search_implication(&state.facts, &after)?
            || self.cache.search_implication(&state.facts, &before)?)
    }

    fn preserved_point(
        &mut self,
        state: &State,
        point: &SequencePoint,
        element: Element,
    ) -> Check<Option<SequencePoint>> {
        for range in &state.ranges {
            if range.kind != RangeKind::PreservedElements(element) {
                continue;
            }
            for (here, earlier) in [
                (&range.destination, &range.source),
                (&range.source, &range.destination),
            ] {
                if here.version != point.version || earlier.version >= point.version {
                    continue;
                }
                self.step()?;
                let relative = point.index.clone().sub(here.index.clone())?;
                let remaining = range
                    .count
                    .clone()
                    .sub(relative.clone())?
                    .sub(Linear::constant(1))?;
                if self.cache.search_implication(&state.facts, &relative)?
                    && self.cache.search_implication(&state.facts, &remaining)?
                {
                    return earlier.advance(&relative).map(Some);
                }
            }
        }
        Ok(None)
    }

    pub(super) fn apply_sequence_frame(
        &mut self,
        mut state: State,
        local: usize,
        index: &Term,
        second: Option<&Term>,
        element: Element,
        assume: bool,
    ) -> Check<Vec<State>> {
        let live = state.local_at(local, false)?.sequence_view()?;
        let entry = state.local_at(local, true)?.sequence_view()?;
        let index = self.proof_term(&mut state, index, false)?;
        let one = Linear::constant(1);
        let first_end = index.clone().add(one.clone())?;
        let mut bounds = vec![index.clone()];
        let mut intervals = vec![(Linear::constant(0), index)];
        let end = if let Some(second) = second {
            let second = self.proof_term(&mut state, second, false)?;
            let between = second.clone().sub(first_end.clone())?;
            bounds.push(between.clone());
            intervals.push((first_end, between));
            second.add(one)?
        } else {
            first_end
        };
        let trailing = live.length.clone().sub(end.clone())?;
        bounds.push(trailing.clone());
        intervals.push((end, trailing));
        for bound in &bounds {
            if assume {
                let Some(bounded) = state.add_fact(bound.clone()) else {
                    return Ok(vec![]);
                };
                state = bounded;
            } else if !self.cache.implies(&state.facts, bound)? {
                return Ok(vec![state]);
            }
        }
        if live.stable != entry.stable || live.length != entry.length {
            return Ok(vec![state]);
        }
        for (start, count) in intervals {
            let Some(destination) = state.sequence_point(&live, start.clone(), false)? else {
                return Ok(vec![state]);
            };
            let Some(source) = state.sequence_point(&entry, start, true)? else {
                return Ok(vec![state]);
            };
            let range = RangeEquality {
                kind: RangeKind::PreservedElements(element),
                destination,
                source,
                count,
            };
            if assume {
                state.add_range(range)?;
            } else if !self.frame_range_holds(&state, range)? {
                return Ok(vec![state]);
            }
        }
        Ok(if assume { vec![state] } else { vec![] })
    }

    pub(super) fn aligned_frame_holds(
        &mut self,
        state: &State,
        span: SequenceSpan,
        earlier: usize,
        element: Element,
    ) -> Check<bool> {
        self.storage_ranges_connect(
            state,
            &RangeEquality {
                kind: RangeKind::PreservedElements(element),
                source: SequencePoint {
                    version: earlier,
                    index: span.start.index.clone(),
                },
                destination: span.start,
                count: span.count,
            },
        )
    }

    pub(super) fn aligned_frame_parts(
        &mut self,
        state: &State,
        destination: usize,
        source: usize,
        element: Element,
    ) -> Check<Vec<SequenceSpan>> {
        let mut parts = Vec::new();
        for range in state.ranges.iter().filter(|range| {
            range.kind == RangeKind::PreservedElements(element)
                && ((range.destination.version == destination && range.source.version == source)
                    || (range.destination.version == source && range.source.version == destination))
        }) {
            self.step()?;
            if self.equal_index(state, &range.destination.index, &range.source.index)? {
                parts.push(SequenceSpan {
                    start: range.destination.clone(),
                    count: range.count.clone(),
                });
            }
        }
        Ok(parts)
    }

    pub(super) fn pair_frame_holds(
        &mut self,
        state: &State,
        destination: SequencePoint,
        source: SequencePoint,
        count: Linear,
        element: Element,
    ) -> Check<bool> {
        self.frame_range_holds(
            state,
            RangeEquality {
                kind: RangeKind::PreservedElements(element),
                destination,
                source,
                count,
            },
        )
    }

    pub(super) fn frame_range_holds(
        &mut self,
        state: &State,
        mut range: RangeEquality,
    ) -> Check<bool> {
        loop {
            if self.range_holds(state, &range)? {
                return Ok(true);
            }
            let Some(write) = self
                .sequence_writes
                .get(&range.destination.version)
                .cloned()
            else {
                return Ok(false);
            };
            self.step()?;
            if !self
                .cache
                .search_implication(&state.facts, &write.count.clone().scale(-1)?)?
                && !self.disjoint_span(state, &range.destination.index, &range.count, &write)?
            {
                return Ok(false);
            }
            range.destination.version = write.start.version;
        }
    }

    pub(super) fn sequence_equality(
        &mut self,
        state: &mut State,
        destination: ProofSequence,
        at: &Term,
        source: ProofSequence,
        offset: &Term,
        count: &Term,
    ) -> Check<RangeProof<5>> {
        let count = self.proof_term(state, count, false)?;
        let destination = self.sequence_window(state, destination, at, &count)?;
        let source = self.sequence_window(state, source, offset, &count)?;
        let equality = match (destination.point, source.point) {
            (Some(destination), Some(source)) => Some(RangeEquality {
                kind: RangeKind::Bytes,
                destination,
                source,
                count: count.clone(),
            }),
            _ => None,
        };
        Ok(RangeProof {
            equality,
            bounds: [
                (count, "same_bytes count may be negative"),
                (destination.start, "same_bytes offset may be negative"),
                (source.start, "same_bytes offset may be negative"),
                (
                    destination.remaining,
                    "same_bytes window may exceed its byte sequence",
                ),
                (
                    source.remaining,
                    "same_bytes window may exceed its byte sequence",
                ),
            ],
        })
    }

    // The symbolic effect may publish a fresh version even when the checked
    // call frame proves the original parameter unchanged on this path.
    pub(super) fn no_write_byte_window_holds(
        &mut self,
        state: &State,
        left: ProofSequence,
        right: ProofSequence,
        window: &RangeEquality,
    ) -> Check<bool> {
        let direct = |view: ProofSequence| {
            view.capture.is_none()
                && !view.file_image
                && !view.storage
                && view.region_offset.is_none()
        };
        if !direct(left) || !direct(right) || left.local != right.local || left.old == right.old {
            return Ok(false);
        }
        let Some(frame) = state.frames.get(&left.local) else {
            return Ok(false);
        };
        let live = state.local_at(left.local, false)?.sequence_view()?;
        let entry = state.local_at(left.local, true)?.sequence_view()?;
        Ok(live.stable.is_some()
            && live.stable == entry.stable
            && self.equal_index(state, &window.destination.index, &window.source.index)?
            && self
                .require(
                    state,
                    frame,
                    "byte window's parameter may have been written",
                )
                .is_ok())
    }

    pub(super) fn apply_allocation_equality(
        &mut self,
        mut state: State,
        destination: ProofStorage,
        source: ProofStorage,
        element: Element,
        assume: bool,
    ) -> Check<Vec<State>> {
        let left = state.storage_owner(destination, element)?;
        let right = state.storage_owner(source, element)?;
        // A one-unit edge denotes identity of the entire backing, even when the
        // initialized length is zero. Only ownership moves and checked callee
        // guarantees supply these edges. Content versions never participate.
        if let (Some((left_root, _)), Some((right_root, _))) =
            (left.initialized.stable, right.initialized.stable)
        {
            if left_root == right_root {
                return Ok(if assume { vec![state] } else { vec![] });
            }
            let root = |version| SequencePoint {
                version,
                index: Linear::constant(0),
            };
            let edge = RangeEquality {
                kind: RangeKind::Allocation(element),
                destination: root(left_root),
                source: root(right_root),
                count: Linear::constant(1),
            };
            if assume {
                if self.function.proof.tracks_storage_contents {
                    state.add_range(edge)?;
                }
                return Ok(vec![state]);
            }
            if self.storage_ranges_connect(&state, &edge)? {
                return Ok(vec![]);
            }
        }
        // The runtime represents both zero-capacity backings by the absence of a mapping.
        if !assume
            && self.equal_index(&state, &left.capacity, &Linear::constant(0))?
            && self.equal_index(&state, &right.capacity, &Linear::constant(0))?
        {
            return Ok(vec![]);
        }
        Ok(vec![state])
    }

    pub(super) fn storage_equality(
        &mut self,
        state: &mut State,
        destination: ProofStorage,
        source: ProofStorage,
        element: Element,
    ) -> Check<RangeProof<2>> {
        let left = state.storage_owner(destination, element)?.initialized;
        let right = state.storage_owner(source, element)?.initialized;
        let delta = left.length.clone().sub(right.length.clone())?;
        let zero = Linear::constant(0);
        let left_point = state.sequence_point(&left, zero.clone(), destination.old)?;
        let right_point = state.sequence_point(&right, zero, source.old)?;
        let equality = match (left_point, right_point) {
            (Some(destination), Some(source)) => Some(RangeEquality {
                kind: RangeKind::Elements(element),
                destination,
                source,
                count: left.length,
            }),
            _ => None,
        };
        Ok(RangeProof {
            equality,
            bounds: [
                (
                    delta.clone(),
                    "same_elements requires equal initialized lengths",
                ),
                (
                    delta.scale(-1)?,
                    "same_elements requires equal initialized lengths",
                ),
            ],
        })
    }

    pub(super) fn typed_range_view(
        &self,
        state: &mut State,
        operand: ProofStorage,
        element: Element,
    ) -> Check<Sequence> {
        if operand.offset.is_none()
            && let Value::Sequence(view) = state.local_at(operand.local, operand.old)?
        {
            return Ok(view);
        }
        Ok(state.storage_owner(operand, element)?.initialized)
    }

    pub(super) fn storage_range(
        &mut self,
        state: &mut State,
        destination: ProofStorage,
        source: ProofStorage,
        start: &Term,
        count: &Term,
        element: Element,
    ) -> Check<RangeProof<4>> {
        let left = self.typed_range_view(state, destination, element)?;
        let right = self.typed_range_view(state, source, element)?;
        let start = self.proof_term(state, start, false)?;
        let count = self.proof_term(state, count, false)?;
        let end = start.clone().add(count.clone())?;
        let left_point = state.sequence_point(&left, start.clone(), destination.old)?;
        let right_point = state.sequence_point(&right, start.clone(), source.old)?;
        let equality = match (left_point, right_point) {
            (Some(destination), Some(source)) => Some(RangeEquality {
                kind: RangeKind::PreservedElements(element),
                destination,
                source,
                count: count.clone(),
            }),
            _ => None,
        };
        Ok(RangeProof {
            equality,
            bounds: [
                (start, "same_elements_range start may be negative"),
                (count, "same_elements_range count may be negative"),
                (
                    left.length.sub(end.clone())?,
                    "same_elements_range exceeds its destination",
                ),
                (
                    right.length.sub(end)?,
                    "same_elements_range exceeds its source",
                ),
            ],
        })
    }

    pub(super) fn apply_sequence_range<const N: usize>(
        &mut self,
        mut state: State,
        equality: Option<RangeEquality>,
        bounds: [(Linear, &'static str); N],
        assume: bool,
    ) -> Check<Vec<State>> {
        if assume {
            for (bound, _) in bounds {
                if state.facts.contains(&bound) {
                    continue;
                }
                let Some(bounded) = state.add_fact(bound) else {
                    return Ok(Vec::new());
                };
                state = bounded;
            }
            if let Some(equality) = equality
                && (matches!(
                    equality.kind,
                    RangeKind::Bytes | RangeKind::PreservedElements(_)
                ) || self.function.proof.tracks_storage_contents)
            {
                state.add_range(equality)?;
            }
        } else {
            for (bound, diagnostic) in &bounds {
                self.prove_nonnegative(&state, bound, diagnostic)?;
            }
            if let Some(equality) = equality {
                let holds = if matches!(equality.kind, RangeKind::PreservedElements(_)) {
                    self.frame_range_holds(&state, equality.clone())?
                } else {
                    self.range_holds(&state, &equality)?
                };
                if holds
                    || self.fixed_fold_transport(&state, &equality)?
                    || self.mutable_sequence_results_equal(&state, &equality)?
                    || self.block_histories_equal(&state, &equality)?
                    || self.computed_results_equal(&state, &equality)?
                    || equality.kind == RangeKind::Bytes
                        && self.join_byte_ranges(&state, &equality)?
                {
                    return Ok(Vec::new());
                }
            }
        }
        Ok(vec![state])
    }

    pub(super) fn byte_sequence_view(
        &mut self,
        state: &mut State,
        sequence: ProofSequence,
    ) -> Check<Sequence> {
        Ok(if let Some(slot) = sequence.capture {
            if sequence.old {
                return Err("captured_bytes cannot be used with old".into());
            }
            state
                .capture(slot)
                .ok_or("byte capture is unavailable on this path")?
                .clone()
        } else if sequence.file_image {
            let capability = state.place(sequence.local)?;
            state
                .stable_file
                .as_ref()
                .filter(|stable| stable.capability == capability)
                .ok_or("file_image requires the same live stable-file premise")?
                .image
                .clone()
        } else if sequence.storage {
            state
                .storage_owner(
                    ProofStorage {
                        local: sequence.local,
                        offset: sequence.region_offset,
                        old: sequence.old,
                    },
                    Element::Unsigned(8),
                )?
                .initialized
        } else if let Some(offset) = sequence.region_offset {
            if let Some(length) = sequence.inline_bytes {
                return state.inline_bytes_view(sequence.local, offset, length, sequence.old);
            }
            let base = state.field_word(sequence.local, offset, sequence.old)?;
            let length = state.field_word(sequence.local, offset + 1, sequence.old)?;
            state
                .unpack(vec![base, length], Ty::ByteRegion)?
                .sequence_view()?
        } else {
            state
                .local_at(sequence.local, sequence.old)?
                .sequence_view()?
        })
    }

    fn sequence_window(
        &mut self,
        state: &mut State,
        sequence: ProofSequence,
        start: &Term,
        count: &Linear,
    ) -> Check<Window> {
        let view = self.byte_sequence_view(state, sequence)?;
        let start = self.proof_term(state, start, false)?;
        Ok(Window {
            point: state.sequence_point(&view, start.clone(), sequence.old)?,
            remaining: view.length.clone().sub(start.clone())?.sub(count.clone())?,
            start,
        })
    }

    pub(super) fn byte_values_equal(
        &mut self,
        state: &State,
        left: &Linear,
        right: &Linear,
    ) -> Check<bool> {
        let (Some(left), Some(right)) = (
            self.sequence_origins.get(left),
            self.sequence_origins.get(right),
        ) else {
            return Ok(false);
        };
        // Only an equality available on this path can connect the two
        // observed content versions.
        if !state.ranges.iter().any(|range| {
            range.kind == RangeKind::Bytes
                && ((range.destination.version == left.version
                    && range.source.version == right.version)
                    || (range.destination.version == right.version
                        && range.source.version == left.version))
        }) {
            return Ok(false);
        }
        let point_equality = RangeEquality::bytes(left.clone(), right.clone(), Linear::constant(1));
        self.range_holds(state, &point_equality)
    }

    fn join_byte_ranges(&mut self, state: &State, goal: &RangeEquality) -> Check<bool> {
        let mut cuts = Vec::new();
        for known in state
            .ranges
            .iter()
            .rev()
            .filter(|known| matches!(known.kind, RangeKind::Bytes | RangeKind::CapturedBytes))
        {
            for point in [&known.destination, &known.source] {
                for endpoint in [&goal.destination, &goal.source] {
                    if point.version != endpoint.version {
                        continue;
                    }
                    self.step()?;
                    let cut = point
                        .index
                        .clone()
                        .add(known.count.clone())?
                        .sub(endpoint.index.clone())?;
                    let rest = goal.count.clone().sub(cut.clone())?;
                    if cut == Linear::constant(0)
                        || rest == Linear::constant(0)
                        || cuts.contains(&cut)
                    {
                        continue;
                    }
                    if cuts.len() == MAX_BYTE_JOIN_CUTS {
                        return Ok(false);
                    }
                    cuts.push(cut.clone());
                    if !self.cache.search_implication(&state.facts, &cut)?
                        || !self.cache.search_implication(&state.facts, &rest)?
                    {
                        continue;
                    }
                    // The same cut is applied to both exact content versions.
                    let prefix = RangeEquality::bytes(
                        goal.destination.clone(),
                        goal.source.clone(),
                        cut.clone(),
                    );
                    let suffix = RangeEquality::bytes(
                        goal.destination.advance(&cut)?,
                        goal.source.advance(&cut)?,
                        rest,
                    );
                    if self.range_holds(state, &prefix)? && self.range_holds(state, &suffix)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    pub(super) fn range_holds(&mut self, state: &State, goal: &RangeEquality) -> Check<bool> {
        if goal.kind == RangeKind::Bytes
            && (!state.captured_bytes.is_empty() || !state.capture_arguments.is_empty())
            && self.captured_range_holds(state, goal, 0)?
        {
            return Ok(true);
        }
        self.ordinary_range_holds(state, goal)
    }

    // Every step resolves a window within one component of the exact capture
    // definition. The content version always moves to an older version.
    fn captured_range_holds(
        &mut self,
        state: &State,
        goal: &RangeEquality,
        depth: usize,
    ) -> Check<bool> {
        if depth == 32 {
            return Ok(false);
        }
        for known in state
            .ranges
            .iter()
            .rev()
            .filter(|fact| fact.kind == RangeKind::CapturedBytes)
        {
            let forward = known.destination.version == goal.destination.version;
            let reverse = known.destination.version == goal.source.version;
            if !forward && !reverse {
                continue;
            }
            self.step()?;
            for (use_definition, point, other) in [
                (forward, &goal.destination, &goal.source),
                (reverse, &goal.source, &goal.destination),
            ] {
                if !use_definition {
                    continue;
                }
                let relative = point.index.clone().sub(known.destination.index.clone())?;
                let remaining = known
                    .count
                    .clone()
                    .sub(relative.clone())?
                    .sub(goal.count.clone())?;
                if !self.cache.search_implication(&state.facts, &relative)?
                    || !self.cache.search_implication(&state.facts, &remaining)?
                {
                    continue;
                }
                let resolved = RangeEquality::bytes(
                    known.source.advance(&relative)?,
                    other.clone(),
                    goal.count.clone(),
                );
                if self.captured_range_holds(state, &resolved, depth + 1)?
                    || self.ordinary_range_holds(state, &resolved)?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn ordinary_range_holds(&mut self, state: &State, goal: &RangeEquality) -> Check<bool> {
        if matches!(goal.kind, RangeKind::MappedElements(_)) {
            return Err("mapped elements require a directional range check".into());
        }
        if self
            .cache
            .search_implication(&state.facts, &goal.count.clone().scale(-1)?)?
        {
            return Ok(true);
        }
        if goal.destination.version == goal.source.version
            && self.equal_index(state, &goal.destination.index, &goal.source.index)?
        {
            return Ok(true);
        }
        if matches!(
            goal.kind,
            RangeKind::Elements(_) | RangeKind::PreservedElements(_)
        ) && self.storage_ranges_connect(state, goal)?
        {
            return Ok(true);
        }
        for range in state.ranges.iter().filter(|range| range.kind == goal.kind) {
            for range in range.orientations() {
                let matched = self.matched_prefix(state, goal, &range);
                // An optional containment search can exhaust its affine budget
                // before reaching a later, already established exact byte range.
                if matched.as_ref().is_err_and(Diagnostic::is_budget)
                    && self.remaining != 0
                    && goal.kind == RangeKind::Bytes
                    && state
                        .ranges
                        .iter()
                        .any(|known| known.orientations().contains(goal))
                {
                    return Ok(true);
                }
                let Some(prefix) = matched? else {
                    continue;
                };
                let remaining = goal.count.clone().sub(prefix.clone())?;
                if self
                    .cache
                    .search_implication(&state.facts, &remaining.clone().scale(-1)?)?
                {
                    return Ok(true);
                }
                if !self.cache.search_implication(&state.facts, &remaining)? {
                    continue;
                }
                let suffix = RangeEquality {
                    kind: goal.kind,
                    destination: goal.destination.advance(&prefix)?,
                    source: goal.source.advance(&prefix)?,
                    count: remaining,
                };
                if goal.kind == RangeKind::Bytes
                    && self.equal_index(state, &suffix.count, &Linear::constant(1))?
                    && self.compared_bytes_equal(state, &suffix.destination, &suffix.source)?
                {
                    return Ok(true);
                }
                for candidate in state.ranges.iter().filter(|range| range.kind == goal.kind) {
                    for candidate in candidate.orientations() {
                        if let Some(coverage) = self.matched_prefix(state, &suffix, &candidate)?
                            && self.cache.search_implication(
                                &state.facts,
                                &coverage.sub(suffix.count.clone())?,
                            )?
                        {
                            return Ok(true);
                        }
                    }
                }
            }
        }
        if goal.kind == RangeKind::Bytes {
            return Ok(self.byte_frame_holds(
                state,
                goal,
                RangeKind::PreservedElements(Element::Unsigned(8)),
            )? || self.byte_frame_with_last_point(state, goal)?
                || self.byte_frame_holds(state, goal, RangeKind::Bytes)?);
        }
        Ok(false)
    }

    fn byte_frame_with_last_point(&mut self, state: &State, goal: &RangeEquality) -> Check<bool> {
        let count = goal.count.clone().sub(Linear::constant(1))?;
        let mut prefix = goal.clone();
        prefix.count = count;
        if !self.byte_frame_holds(
            state,
            &prefix,
            RangeKind::PreservedElements(Element::Unsigned(8)),
        )? || !self.cache.search_implication(&state.facts, &prefix.count)?
        {
            return Ok(false);
        }
        let left = goal.destination.advance(&prefix.count)?;
        let right = goal.source.advance(&prefix.count)?;
        let (Some(left), Some(right)) = (
            self.observed_storage_point(state, &left, Ty::Unsigned(8))?,
            self.observed_storage_point(state, &right, Ty::Unsigned(8))?,
        ) else {
            return Ok(false);
        };
        self.equal_index(state, &left, &right)
    }

    fn byte_frame_holds(
        &mut self,
        state: &State,
        goal: &RangeEquality,
        kind: RangeKind,
    ) -> Check<bool> {
        for requested in goal.orientations() {
            for frame in state.ranges.iter().filter(|range| range.kind == kind) {
                for frame in frame.orientations() {
                    if frame.destination.version != requested.destination.version {
                        continue;
                    }
                    let relative = requested
                        .destination
                        .index
                        .clone()
                        .sub(frame.destination.index)?;
                    let slack = frame
                        .count
                        .sub(relative.clone())?
                        .sub(requested.count.clone())?;
                    if !self.cache.search_implication(&state.facts, &relative)?
                        || !self.cache.search_implication(&state.facts, &slack)?
                    {
                        continue;
                    }
                    let destination = frame.source.advance(&relative)?;
                    if destination.version == requested.source.version
                        && self.equal_index(state, &destination.index, &requested.source.index)?
                    {
                        return Ok(true);
                    }
                    let transferred = RangeEquality::bytes(
                        destination,
                        requested.source.clone(),
                        requested.count.clone(),
                    );
                    for known in state
                        .ranges
                        .iter()
                        .filter(|range| range.kind == RangeKind::Bytes)
                    {
                        for known in known.orientations() {
                            if let Some(prefix) =
                                self.matched_prefix(state, &transferred, &known)?
                                && self.cache.search_implication(
                                    &state.facts,
                                    &prefix.sub(transferred.count.clone())?,
                                )?
                            {
                                return Ok(true);
                            }
                        }
                    }
                }
            }
        }
        Ok(false)
    }

    // Each edge must cover the requested aligned interval. Whole-owner
    // proofs still connect only zero-based prefixes.
    fn storage_ranges_connect(&mut self, state: &State, goal: &RangeEquality) -> Check<bool> {
        let zero = Linear::constant(0);
        let typed_window = match goal.kind {
            RangeKind::PreservedElements(element) => Some(element),
            _ => None,
        };
        if typed_window.is_some() {
            if !self.equal_index(state, &goal.destination.index, &goal.source.index)? {
                return Ok(false);
            }
        } else if goal.destination.index != zero || goal.source.index != zero {
            return Ok(false);
        }
        let mut edges = BTreeMap::<usize, Vec<&RangeEquality>>::new();
        for range in state.ranges.iter().filter(|range| {
            range.kind == goal.kind
                || typed_window.is_some_and(|element| range.kind == RangeKind::Elements(element))
        }) {
            edges
                .entry(range.destination.version)
                .or_default()
                .push(range);
            edges.entry(range.source.version).or_default().push(range);
        }
        let mut pending = VecDeque::from([goal.destination.version]);
        let mut reached = BTreeSet::from([goal.destination.version]);
        while let Some(version) = pending.pop_front() {
            let Some(ranges) = edges.get(&version) else {
                continue;
            };
            for range in ranges {
                self.step()?;
                let other = if range.destination.version == version {
                    range.source.version
                } else {
                    range.destination.version
                };
                if reached.contains(&other) {
                    continue;
                }
                let start = &range.destination.index;
                let remaining = if typed_window.is_some() {
                    let relative = goal.destination.index.clone().sub(start.clone())?;
                    if !self.equal_index(state, start, &range.source.index)?
                        || !self.cache.search_implication(&state.facts, &relative)?
                    {
                        continue;
                    }
                    range.count.clone().sub(relative)?.sub(goal.count.clone())?
                } else {
                    if !self.equal_index(state, start, &zero)?
                        || !self.equal_index(state, &range.source.index, &zero)?
                    {
                        continue;
                    }
                    range.count.clone().sub(goal.count.clone())?
                };
                if !self.cache.search_implication(&state.facts, &remaining)? {
                    continue;
                }
                if other == goal.source.version {
                    return Ok(true);
                }
                reached.insert(other);
                pending.push_back(other);
            }
        }
        Ok(false)
    }

    fn compared_bytes_equal(
        &mut self,
        state: &State,
        left: &SequencePoint,
        right: &SequencePoint,
    ) -> Check<bool> {
        let left = self
            .sequence_reads
            .get(&left.version)
            .and_then(|reads| reads.get(&(left.index.clone(), 8, false)))
            .cloned();
        let right = self
            .sequence_reads
            .get(&right.version)
            .and_then(|reads| reads.get(&(right.index.clone(), 8, false)))
            .cloned();
        match (left, right) {
            (Some(left), Some(right)) => self.equal_index(state, &left, &right),
            _ => Ok(false),
        }
    }

    fn matched_prefix(
        &mut self,
        state: &State,
        goal: &RangeEquality,
        range: &RangeEquality,
    ) -> Check<Option<Linear>> {
        self.step()?;
        if goal.kind != range.kind
            || goal.destination.version != range.destination.version
            || goal.source.version != range.source.version
        {
            return Ok(None);
        }
        let delta = goal
            .destination
            .index
            .clone()
            .sub(range.destination.index.clone())?;
        let source_delta = goal.source.index.clone().sub(range.source.index.clone())?;
        let prefix = range.count.clone().sub(delta.clone())?;
        if self.equal_index(state, &delta, &source_delta)?
            && self.cache.search_implication(&state.facts, &delta)?
            && self.cache.search_implication(&state.facts, &prefix)?
        {
            return Ok(Some(prefix));
        }
        Ok(None)
    }

    pub(super) fn equal_index(
        &mut self,
        state: &State,
        left: &Linear,
        right: &Linear,
    ) -> Check<bool> {
        if left == right {
            return Ok(true);
        }
        let difference = left.clone().sub(right.clone())?;
        Ok(self.cache.search_implication(&state.facts, &difference)?
            && self
                .cache
                .search_implication(&state.facts, &difference.scale(-1)?)?)
    }
}

#[cfg(test)]
mod tests {
    use crate::{core_validate, elaborate, parser::parse_source, proof, proof_cache::Cache};

    const COPY: &str = r#"
function copy(
    destination: &mutable Slice<UInt8>, at: UnsignedWord, source: &Slice<UInt8>,
    offset: UnsignedWord, length: UnsignedWord,
) -> Bool effects { write(destination), read(source) }
    ensures if at + length <= destination.len and offset + length <= source.len {
        result and same_bytes(destination, at, old(source), offset, length)
    } else {
        result == false and unchanged(destination)
    }
    terminates
{
    if at > destination.len or length > destination.len - at
        or offset > source.len or length > source.len - offset
    { return false }
    let mutable index: UnsignedWord = 0
    while index < length
        invariant index <= length
        invariant same_bytes(destination, at, old(source), offset, index)
        decreases length - index
    {
        destination[at + index] = source[offset + index]
        index = index + 1
    }
    true
}

function main() -> UInt8 { 0 }
"#;

    const GROW: &str = r#"
external function map(capacity: UnsignedWord) -> ByteRegion
    effects { host_io } = "memory_map";
external function unmap(owner: ByteRegion) -> () effects { host_io } = "memory_unmap";

function grow(owner: ByteRegion, used: UnsignedWord, requested: UnsignedWord) -> ByteRegion
    effects { host_io }
    ensures if result.len == old(owner.len) {
        same_bytes(result, 0, old(owner), 0, old(owner.len))
    } else {
        requested > old(owner.len) and result.len == requested and used <= old(owner.len)
            and same_bytes(result, 0, old(owner), 0, used)
    }
{
    if used > owner.len or requested <= owner.len { return owner }
    let mutable next = map(requested)
    if next.len != requested {
        unmap(next)
        return owner
    }
    if copy(&mutable next, 0, &owner, 0, used) == false {
        unmap(next)
        return owner
    }
    unmap(owner)
    next
}

function expand(owner: ByteRegion, used: UnsignedWord, requested: UnsignedWord) -> ByteRegion
    effects { host_io }
    requires used <= owner.len and requested > owner.len
    ensures same_bytes(result, 0, old(owner), 0, used)
{
    grow(owner, used, requested)
}

function extent_after_expand(owner: ByteRegion, used: UnsignedWord, requested: UnsignedWord) -> ByteRegion
    effects { host_io }
    requires used <= owner.len and requested > owner.len
    ensures result.len >= used
{
    expand(owner, used, requested)
}
"#;

    const SPLIT: &str = r#"
function split_copy(backing: &mutable Slice<UInt8>) -> ()
    effects { read(backing), write(backing) }
    requires backing.len >= 2
    ensures same_bytes(backing, 0, old(backing), 1, 1)
    terminates
{
    let split: UnsignedWord = 1
    let end: UnsignedWord = 2
    copy(&mutable backing[0..split], 0, &backing[split..end], 0, 1);
}
"#;

    fn check(source: &str, replay: bool) -> Result<(), String> {
        let source = parse_source(source)?;
        let program = elaborate::elaborate(&source, &[], false)?;
        core_validate::validate(&program)?;
        let mut cache = Cache::default();
        proof::verify(&program, &mut cache)?;
        if replay {
            let mut retained = Cache::decode(&cache.encode())?;
            retained.require_replay();
            proof::verify(&program, &mut retained)?;
        }
        Ok(())
    }

    #[test]
    fn proves_runtime_copy_windows_and_rejects_content_and_bound_changes() {
        check(COPY, true).unwrap();
        for (original, replacement, expected) in [
            (
                "destination[at + index] = source[offset + index]",
                "destination[at + index] = source[offset]",
                "loop invariant is not preserved",
            ),
            (
                "destination[at + index] = source[offset + index]",
                "destination[at + index] = source[offset + index]\n        destination[at] = 0",
                "loop invariant is not preserved",
            ),
            (
                "result and same_bytes(destination, at, old(source), offset, length)",
                "result and same_bytes(destination, at, old(source), offset, length + 1)",
                "same_bytes window may exceed",
            ),
            (
                "result and same_bytes(destination, at, old(source), offset, length)",
                "result or same_bytes(destination, at, old(source), offset, length)",
                "same_bytes is supported as a positive conjunct",
            ),
        ] {
            let changed = COPY.replace(original, replacement);
            assert_ne!(changed, COPY);
            let error = check(&changed, false).unwrap_err();
            assert!(error.contains(expected), "{error}");
        }
    }

    #[test]
    fn composes_growth_with_a_moved_entry_owner_and_a_new_mapping() {
        let source = format!("{COPY}\n{GROW}");
        check(&source, true).unwrap();
        let changed = source.replace(
            "copy(&mutable next, 0, &owner, 0, used)",
            "copy(&mutable next, 0, &owner, 0, 0)",
        );
        let error = check(&changed, false).unwrap_err();
        assert!(error.contains("postcondition"), "{error}");

        let changed = source.replace(
            "ensures same_bytes(result, 0, old(owner), 0, used)",
            "ensures same_bytes(result, 0, owner, 0, used)",
        );
        let error = check(&changed, false).unwrap_err();
        assert!(
            error.contains("proof references unavailable local"),
            "{error}"
        );

        let reused = format!(
            r#"{source}
function remap(owner: ByteRegion) -> ByteRegion effects {{ host_io }}
    ensures if result.len == old(owner.len) {{
        same_bytes(result, 0, old(owner), 0, old(owner.len))
    }} else {{
        true
    }}
{{
    let mutable slot = owner
    let count = slot.len
    unmap(slot)
    slot = map(count)
    slot
}}
"#
        );
        let error = check(&reused, false).unwrap_err();
        assert!(error.contains("postcondition"), "{error}");
    }

    #[test]
    fn split_copy_preserves_shared_backing_identity_across_a_write() {
        let source = format!("{COPY}\n{SPLIT}");
        check(&source, true).unwrap();
        let changed = source.replace(
            "same_bytes(backing, 0, old(backing), 1, 1)",
            "same_bytes(backing, 0, old(backing), 0, 1)",
        );
        let error = check(&changed, false).unwrap_err();
        assert!(error.contains("postcondition"), "{error}");
    }
}
