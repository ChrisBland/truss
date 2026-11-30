// Copyright Bret Taylor

//! Checked inductive reachability for a versioned linear-probe index.

#[path = "proof_probe_append.rs"]
mod append;
#[path = "proof_probe_exclusion.rs"]
mod exclusion;
#[path = "proof_probe_frame.rs"]
mod frame;

use super::Comparison;
use super::fold::FoldEvidence;
use super::quantified::ranked::fnv_window_call;
use super::quantified::{
    LogicalBody, LogicalSequence, LogicalTerm, ObservedView, QuantifiedArgument,
    close_quantified_body,
};
use super::sequence::{RangeEquality, RangeKind};
use super::{
    Check, Checker, FoldAlphabet, ProofStorage, Sequence, SequencePoint, SequenceSpan, State, Term,
};
use crate::ir::{Binary, Element, Ty};
use crate::linear::Linear;

const WORD: Ty = Ty::Unsigned(64);

#[derive(Debug)]
pub struct ProbeIndexSpec {
    pub rows: ProbeOperand,
    pub arena: ProbeOperand,
    pub buckets: Option<ProbeOperand>,
    pub initialized: Term,
    pub row_type: Ty,
    pub row_fields: [usize; 2],
    pub placement: Option<ProbePlacement>,
    pub rejection: Option<ProbeRejection>,
    pub refresh: Option<Term>,
    pub uniqueness: Option<UniqueKeysProof>,
    pub allows_empty_ring: bool,
}

#[derive(Debug)]
pub enum UniqueKeysProof {
    Claim,
    Append {
        key: ProbeOperand,
        previous_count: Term,
    },
    Refresh {
        changed: Term,
    },
}

#[derive(Debug)]
pub struct ProbeVacancy {
    pub buckets: ProbeOperand,
    pub hash: Term,
    pub position: Term,
    pub home: Option<Term>,
}

struct ResolvedVacancy {
    buckets: ProbeWindow,
    hash: Linear,
    position: Linear,
}

impl ResolvedVacancy {
    fn formula(&self) -> LogicalBody {
        let value = LogicalTerm::Free;
        let zero = value(Linear::constant(0));
        let extent = value(self.buckets.extent.clone());
        let position = value(self.position.clone());
        let hash = value(self.hash.clone());
        let home = LogicalTerm::WordOperation {
            operator: Binary::Modulo,
            width: 64,
            left: Box::new(hash.clone()),
            right: Box::new(extent.clone()),
        };
        let compare = LogicalBody::Compare;
        let and = |a, b| LogicalBody::And(Box::new(a), Box::new(b));
        let conditional =
            |guard, yes, no| LogicalBody::If(Box::new(guard), Box::new(yes), Box::new(no));
        let subtract = |a, b| LogicalTerm::Subtract(Box::new(a), Box::new(b));
        let read = |index| LogicalTerm::Read {
            sequence: ObservedView::at(self.buckets.point.clone(), self.buckets.extent.clone()),
            index: Box::new(index),
            ty: WORD,
            projection: None,
        };
        let occupied = |start, count| LogicalBody::Quantify {
            existential: false,
            extent: count,
            body: Box::new(compare(
                Comparison::Greater,
                read(LogicalTerm::Add(
                    Box::new(start),
                    Box::new(LogicalTerm::Bound(0)),
                )),
                zero.clone(),
            )),
        };
        let open_path = conditional(
            compare(Comparison::GreaterEqual, position.clone(), home.clone()),
            occupied(home.clone(), subtract(position.clone(), home.clone())),
            and(
                occupied(home.clone(), subtract(extent.clone(), home)),
                occupied(zero.clone(), position.clone()),
            ),
        );
        let admitted = and(
            compare(Comparison::GreaterEqual, position.clone(), zero.clone()),
            and(
                compare(Comparison::Less, position.clone(), extent),
                and(
                    compare(Comparison::GreaterEqual, hash.clone(), zero.clone()),
                    compare(
                        Comparison::LessEqual,
                        hash,
                        value(Linear::constant(u64::MAX.into())),
                    ),
                ),
            ),
        );
        conditional(
            admitted,
            and(compare(Comparison::Equal, read(position), zero), open_path),
            LogicalBody::Truth(false),
        )
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ProbeOperand {
    pub local: usize,
    pub offset: Option<usize>,
    pub ty: Ty,
    pub old: bool,
}

impl ProbeOperand {
    pub(super) fn sequence(self, state: &mut State) -> Check<Sequence> {
        if let Ty::Storage { element } = self.ty {
            return Ok(state
                .storage_owner(
                    ProofStorage {
                        local: self.local,
                        offset: self.offset,
                        old: self.old,
                    },
                    element,
                )?
                .initialized);
        }
        state.local_at(self.local, self.old)?.sequence_view()
    }
}

#[derive(Debug)]
pub struct ProbePlacement {
    pub hash: Term,
    pub home: Term,
    pub position: Term,
}

#[derive(Debug)]
pub struct ProbeRejection {
    pub key: ProbeOperand,
    pub home: Term,
    pub kind: ProbeQueryKind,
    pub whole_rows: bool,
    pub conflict: Option<Term>,
    pub same_row: Option<(Term, Term)>,
    pub step: Option<(Term, Term)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProbeQueryKind {
    Rejected,
    Stopped,
    Absent,
    RowKeys,
}

#[derive(Clone, PartialEq, Eq)]
struct ProbeWindow {
    point: SequencePoint,
    extent: Linear,
}

impl ProbeWindow {
    fn at(state: &State, view: &Sequence, old: bool) -> Check<Self> {
        Ok(Self {
            point: state
                .sequence_point(view, Linear::constant(0), old)?
                .ok_or("probe evidence needs a tracked sequence backing")?,
            extent: view.length.clone(),
        })
    }
}

impl From<&ObservedView> for ProbeWindow {
    fn from(view: &ObservedView) -> Self {
        let (point, extent) = view.parts();
        Self {
            point: point.clone(),
            extent: extent.clone(),
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct ProbeFact {
    rows: ProbeWindow,
    arena: ProbeWindow,
    buckets: ProbeWindow,
    initialized: Linear,
    row_type: Ty,
    row_fields: [usize; 2],
    query: Option<(ProbeWindow, Linear, ProbeQueryKind)>,
    unique: bool,
    allows_empty_ring: bool,
}

impl ProbeFact {
    fn index_reachability(&self) -> Option<LogicalBody> {
        if self.unique || self.query.is_some() {
            return None;
        }
        let read = |window: &ProbeWindow, index, ty, projection| LogicalTerm::Read {
            sequence: ObservedView::at(window.point.clone(), window.extent.clone()),
            index: Box::new(index),
            ty,
            projection,
        };
        let index = LogicalTerm::Bound(0);
        let zero = LogicalTerm::Free(Linear::constant(0));
        let one = LogicalTerm::Free(Linear::constant(1));
        let extent = LogicalTerm::Free(self.buckets.extent.clone());
        let lane = |field| {
            read(
                &self.rows,
                index.clone(),
                WORD,
                Some((self.row_type, field)),
            )
        };
        let [offset, length] = self.row_fields.map(lane);
        let add = |a, b| LogicalTerm::Add(Box::new(a), Box::new(b));
        let sub = |a, b| LogicalTerm::Subtract(Box::new(a), Box::new(b));
        let if_then =
            |guard, yes, no| LogicalBody::If(Box::new(guard), Box::new(yes), Box::new(no));
        let compare = LogicalBody::Compare;
        let end = add(offset.clone(), length.clone());
        let arena = LogicalSequence::View {
            place: ObservedView::at(self.arena.point.clone(), self.arena.extent.clone()),
            element: Element::Unsigned(8),
        };
        let key = LogicalSequence::Slice {
            sequence: Box::new(arena),
            first: Box::new(offset),
            end: Box::new(end.clone()),
        };
        let home = LogicalTerm::WordOperation {
            operator: Binary::Modulo,
            width: 64,
            left: Box::new(fnv_window_call(key, length)),
            right: Box::new(extent.clone()),
        };
        let position = LogicalTerm::Bound(1);
        let marker = compare(
            Comparison::Equal,
            read(&self.buckets, position.clone(), WORD, None),
            add(index, one),
        );
        let occupied = |start: LogicalTerm, end| LogicalBody::Quantify {
            existential: false,
            extent: sub(end, start.clone()),
            body: Box::new(compare(
                Comparison::Greater,
                read(&self.buckets, add(start, LogicalTerm::Bound(2)), WORD, None),
                zero.clone(),
            )),
        };
        let direct = occupied(home.clone(), position.clone());
        let wrap = LogicalBody::And(
            Box::new(occupied(home.clone(), extent.clone())),
            Box::new(occupied(zero.clone(), position.clone())),
        );
        let path = if_then(
            compare(Comparison::GreaterEqual, position, home),
            direct,
            wrap,
        );
        let reached = LogicalBody::Quantify {
            existential: true,
            extent: extent.clone(),
            body: Box::new(LogicalBody::And(Box::new(marker), Box::new(path))),
        };
        let valid = compare(
            Comparison::LessEqual,
            end,
            LogicalTerm::Free(self.arena.extent.clone()),
        );
        let full_index = LogicalBody::Quantify {
            existential: false,
            extent: LogicalTerm::Free(self.initialized.clone()),
            body: Box::new(LogicalBody::And(Box::new(valid), Box::new(reached))),
        };
        Some(if self.allows_empty_ring {
            if_then(
                compare(Comparison::Equal, extent, zero),
                LogicalBody::Truth(true),
                full_index,
            )
        } else {
            full_index
        })
    }

    fn index_origin(&self, formula: &LogicalBody) -> Option<Self> {
        let (strict, optional) = match formula {
            LogicalBody::If(_, _, strict) => (strict.as_ref(), true),
            strict => (strict, false),
        };
        let LogicalBody::Quantify {
            existential: false,
            extent: LogicalTerm::Free(initialized),
            body,
        } = strict
        else {
            return None;
        };
        let LogicalBody::And(valid, reachable) = body.as_ref() else {
            return None;
        };
        let LogicalBody::Compare(_, LogicalTerm::Add(offset, _), _) = valid.as_ref() else {
            return None;
        };
        let LogicalTerm::Read { sequence: rows, .. } = offset.as_ref() else {
            return None;
        };
        let LogicalBody::Quantify {
            existential: true,
            body: reached,
            ..
        } = reachable.as_ref()
        else {
            return None;
        };
        let LogicalBody::And(marker, path) = reached.as_ref() else {
            return None;
        };
        let LogicalBody::Compare(
            _,
            LogicalTerm::Read {
                sequence: buckets, ..
            },
            _,
        ) = marker.as_ref()
        else {
            return None;
        };
        let LogicalBody::If(ordered, _, _) = path.as_ref() else {
            return None;
        };
        let LogicalBody::Compare(_, _, LogicalTerm::WordOperation { left: hash, .. }) =
            ordered.as_ref()
        else {
            return None;
        };
        let LogicalTerm::RankedCall { arguments, .. } = hash.as_ref() else {
            return None;
        };
        let Some(QuantifiedArgument::Sequence(LogicalSequence::Slice { sequence, .. })) =
            arguments.first()
        else {
            return None;
        };
        let LogicalSequence::View { place: arena, .. } = sequence.as_ref() else {
            return None;
        };
        let origin = Self {
            rows: ProbeWindow::from(rows),
            arena: ProbeWindow::from(arena),
            buckets: ProbeWindow::from(buckets),
            initialized: initialized.clone(),
            query: None,
            unique: false,
            allows_empty_ring: optional,
            ..self.clone()
        };
        (origin.index_reachability().as_ref() == Some(formula)).then_some(origin)
    }

    fn cyclic_rejection(&self) -> Option<LogicalBody> {
        let Some((key, home, kind @ (ProbeQueryKind::Rejected | ProbeQueryKind::Stopped))) =
            &self.query
        else {
            return None;
        };
        let extent = LogicalTerm::Free(self.buckets.extent.clone());
        let home = LogicalTerm::Free(home.clone());
        let inspected = LogicalTerm::Free(self.initialized.clone());
        let zero = LogicalTerm::Free(Linear::constant(0));
        let one = LogicalTerm::Free(Linear::constant(1));
        let compare = LogicalBody::Compare;
        let if_then =
            |guard, yes, no| LogicalBody::If(Box::new(guard), Box::new(yes), Box::new(no));
        let and = |left, right| LogicalBody::And(Box::new(left), Box::new(right));
        let add = |left, right| LogicalTerm::Add(Box::new(left), Box::new(right));
        let sub = |left, right| LogicalTerm::Subtract(Box::new(left), Box::new(right));
        let tail = sub(extent.clone(), home.clone());
        let home_valid = and(
            compare(Comparison::GreaterEqual, home.clone(), zero.clone()),
            compare(Comparison::Less, home.clone(), extent.clone()),
        );
        let slot = |at| LogicalTerm::Read {
            sequence: ObservedView::at(self.buckets.point.clone(), self.buckets.extent.clone()),
            index: Box::new(at),
            ty: WORD,
            projection: None,
        };
        let rejected = |marker: LogicalTerm| {
            if_then(
                compare(Comparison::Greater, marker.clone(), zero.clone()),
                if_then(
                    compare(
                        Comparison::Greater,
                        marker.clone(),
                        LogicalTerm::Free(self.rows.extent.clone()),
                    ),
                    LogicalBody::Truth(true),
                    self.row_nonmatch_at(key, sub(marker, one.clone())),
                ),
                LogicalBody::Truth(false),
            )
        };
        let distance = LogicalTerm::Bound(0);
        let rejected_prefix = LogicalBody::Quantify {
            existential: false,
            extent: inspected.clone(),
            body: Box::new(if_then(
                home_valid.clone(),
                if_then(
                    compare(Comparison::Less, distance.clone(), tail.clone()),
                    rejected(slot(add(home.clone(), distance.clone()))),
                    rejected(slot(sub(distance, tail.clone()))),
                ),
                LogicalBody::Truth(false),
            )),
        };
        if *kind == ProbeQueryKind::Rejected {
            return Some(rejected_prefix);
        }
        let vacant = |index| compare(Comparison::Equal, slot(index), zero.clone());
        let stop = if_then(
            compare(Comparison::Less, inspected.clone(), extent.clone()),
            if_then(
                home_valid,
                if_then(
                    compare(Comparison::Less, inspected.clone(), tail.clone()),
                    vacant(add(home, inspected.clone())),
                    vacant(sub(inspected.clone(), tail)),
                ),
                LogicalBody::Truth(false),
            ),
            compare(Comparison::Equal, inspected, extent),
        );
        Some(and(rejected_prefix, stop))
    }

    fn row_uniqueness(&self) -> LogicalBody {
        let read_lane = |at, field| LogicalTerm::Read {
            sequence: ObservedView::at(self.rows.point.clone(), self.rows.extent.clone()),
            index: Box::new(LogicalTerm::Bound(at)),
            ty: WORD,
            projection: Some((self.row_type, field)),
        };
        let sum = |left, right| LogicalTerm::Add(Box::new(left), Box::new(right));
        let [offset_field, length_field] = self.row_fields;
        let left_offset = read_lane(0, offset_field);
        let left_length = read_lane(0, length_field);
        let right_offset = read_lane(1, offset_field);
        let right_length = read_lane(1, length_field);
        let compare = LogicalBody::Compare;
        let valid = |offset, length| {
            compare(
                Comparison::LessEqual,
                sum(offset, length),
                LogicalTerm::Free(self.arena.extent.clone()),
            )
        };
        let byte = |offset| LogicalTerm::Read {
            sequence: ObservedView::at(self.arena.point.clone(), self.arena.extent.clone()),
            index: Box::new(sum(offset, LogicalTerm::Bound(2))),
            ty: Ty::Unsigned(8),
            projection: None,
        };
        let different = LogicalBody::Quantify {
            existential: true,
            extent: left_length.clone(),
            body: Box::new(compare(
                Comparison::NotEqual,
                byte(left_offset.clone()),
                byte(right_offset.clone()),
            )),
        };
        let same_length = compare(Comparison::Equal, left_length.clone(), right_length.clone());
        let left_valid = valid(left_offset, left_length);
        let right_valid = valid(right_offset, right_length);
        let row_pairs = LogicalBody::Quantify {
            existential: false,
            extent: LogicalTerm::Bound(0),
            body: Box::new(LogicalBody::If(
                Box::new(LogicalBody::And(
                    Box::new(right_valid),
                    Box::new(same_length),
                )),
                Box::new(different),
                Box::new(LogicalBody::Truth(true)),
            )),
        };
        LogicalBody::Quantify {
            existential: false,
            extent: LogicalTerm::Free(self.initialized.clone()),
            body: Box::new(LogicalBody::And(Box::new(left_valid), Box::new(row_pairs))),
        }
    }

    fn uniqueness_origin(&self, formula: &LogicalBody) -> Option<Self> {
        let LogicalBody::Quantify {
            existential: false,
            extent: LogicalTerm::Free(initialized),
            body,
        } = formula
        else {
            return None;
        };
        let LogicalBody::And(valid, pairs) = body.as_ref() else {
            return None;
        };
        let LogicalBody::Compare(_, LogicalTerm::Add(offset, _), _) = valid.as_ref() else {
            return None;
        };
        let LogicalTerm::Read { sequence: rows, .. } = offset.as_ref() else {
            return None;
        };
        let LogicalBody::Quantify { body: pair, .. } = pairs.as_ref() else {
            return None;
        };
        let LogicalBody::If(_, different, _) = pair.as_ref() else {
            return None;
        };
        let LogicalBody::Quantify { body: bytes, .. } = different.as_ref() else {
            return None;
        };
        let LogicalBody::Compare(
            _,
            LogicalTerm::Read {
                sequence: arena, ..
            },
            _,
        ) = bytes.as_ref()
        else {
            return None;
        };
        let rows = ProbeWindow::from(rows);
        let origin = Self {
            buckets: rows.clone(),
            rows,
            arena: ProbeWindow::from(arena),
            initialized: initialized.clone(),
            query: None,
            unique: true,
            ..self.clone()
        };
        (origin.row_uniqueness() == *formula).then_some(origin)
    }

    /// Read the exact row and arena snapshots carried by a generic
    /// universal. A different formula cannot supply a frame origin.
    fn row_prefix_origin(&self, formula: &LogicalBody) -> Option<Self> {
        let LogicalBody::Quantify {
            existential: false,
            extent: LogicalTerm::Free(initialized),
            body,
        } = formula
        else {
            return None;
        };
        let LogicalBody::Or(shape, detail) = body.as_ref() else {
            return None;
        };
        let LogicalBody::Compare(_, LogicalTerm::Read { sequence: rows, .. }, _) = shape.as_ref()
        else {
            return None;
        };
        let LogicalBody::Or(_, mismatch) = detail.as_ref() else {
            return None;
        };
        let LogicalBody::Quantify { body: mismatch, .. } = mismatch.as_ref() else {
            return None;
        };
        let LogicalBody::Compare(
            _,
            LogicalTerm::Read {
                sequence: arena, ..
            },
            _,
        ) = mismatch.as_ref()
        else {
            return None;
        };
        let rows = ProbeWindow::from(rows);
        let origin = Self {
            buckets: rows.clone(),
            rows,
            arena: ProbeWindow::from(arena),
            initialized: initialized.clone(),
            ..self.clone()
        };
        (origin.row_rejection_prefix().as_ref() == Some(formula)).then_some(origin)
    }

    fn row_absence(&self) -> Option<Self> {
        let Some((key, _, ProbeQueryKind::Absent)) = &self.query else {
            return None;
        };
        Some(Self {
            buckets: self.rows.clone(),
            initialized: self.rows.extent.clone(),
            query: Some((key.clone(), Linear::constant(0), ProbeQueryKind::RowKeys)),
            allows_empty_ring: false,
            ..self.clone()
        })
    }

    fn row_rejection_prefix(&self) -> Option<LogicalBody> {
        let Some((key, _, ProbeQueryKind::RowKeys)) = &self.query else {
            return None;
        };
        Some(LogicalBody::Quantify {
            existential: false,
            extent: LogicalTerm::Free(self.initialized.clone()),
            body: Box::new(self.row_nonmatch(key)),
        })
    }

    fn row_nonmatch(&self, key: &ProbeWindow) -> LogicalBody {
        self.row_nonmatch_at(key, LogicalTerm::Bound(0))
    }

    fn row_nonmatch_at(&self, key: &ProbeWindow, at: LogicalTerm) -> LogicalBody {
        let value = LogicalTerm::Free;
        let witness = LogicalTerm::Bound(1);
        let lane = |field| LogicalTerm::Read {
            sequence: ObservedView::at(self.rows.point.clone(), self.rows.extent.clone()),
            index: Box::new(at.clone()),
            ty: WORD,
            projection: Some((self.row_type, field)),
        };
        let [offset, length] = self.row_fields.map(lane);
        let read = |window: &ProbeWindow, index| LogicalTerm::Read {
            sequence: ObservedView::at(window.point.clone(), window.extent.clone()),
            index: Box::new(index),
            ty: Ty::Unsigned(8),
            projection: None,
        };
        let sum = |left, right| LogicalTerm::Add(Box::new(left), Box::new(right));
        let compare = LogicalBody::Compare;
        let wrong_length = compare(
            Comparison::NotEqual,
            length.clone(),
            value(key.extent.clone()),
        );
        let invalid_span = compare(
            Comparison::Greater,
            sum(offset.clone(), length),
            value(self.arena.extent.clone()),
        );
        let mismatch = LogicalBody::Quantify {
            existential: true,
            extent: value(key.extent.clone()),
            body: Box::new(compare(
                Comparison::NotEqual,
                read(&self.arena, sum(offset, witness.clone())),
                read(key, witness),
            )),
        };
        LogicalBody::Or(
            Box::new(wrong_length),
            Box::new(LogicalBody::Or(Box::new(invalid_span), Box::new(mismatch))),
        )
    }
}

struct Placement {
    hash: Linear,
    home: Linear,
    position: Linear,
    offset: Linear,
    length: Linear,
}

impl Checker<'_> {
    pub(super) fn apply_probe_vacancy(
        &mut self,
        mut state: State,
        spec: &ProbeVacancy,
        truth: bool,
    ) -> Check<Vec<State>> {
        let buckets = spec.buckets.sequence(&mut state)?;
        let point = ProbeWindow::at(&state, &buckets, spec.buckets.old)?;
        let hash = self.proof_term(&mut state, &spec.hash, false)?;
        let position = self.proof_term(&mut state, &spec.position, false)?;
        let vacancy = ResolvedVacancy {
            buckets: point,
            hash,
            position,
        };
        if truth {
            self.admit_closed_claim(&mut state, vacancy.formula())?;
            return Ok(vec![state]);
        }
        let holds = if let Some(home) = &spec.home {
            let home = self.proof_term(&mut state, home, false)?;
            let row = Placement {
                hash: vacancy.hash.clone(),
                home,
                position: vacancy.position.clone(),
                offset: Linear::constant(0),
                length: Linear::constant(0),
            };
            let one = Linear::constant(1);
            let mut bounds = true;
            for value in [
                row.home.clone(),
                row.position.clone(),
                vacancy
                    .buckets
                    .extent
                    .clone()
                    .sub(row.home.clone())?
                    .sub(one.clone())?,
                vacancy
                    .buckets
                    .extent
                    .clone()
                    .sub(row.position.clone())?
                    .sub(one)?,
            ] {
                bounds &= self.cache.search_implication(&state.facts, &value)?;
            }
            let position = vacancy.buckets.point.advance(&vacancy.position)?;
            let marker = self.observed_storage_point(&state, &position, WORD)?;
            bounds
                && self.probe_home_is_remainder(&state, &row, &vacancy.buckets.extent)?
                && self.open_probe_path(&state, &vacancy.buckets, &row)?
                && if let Some(marker) = marker {
                    self.equal_index(&state, &marker, &Linear::constant(0))?
                } else {
                    false
                }
        } else {
            self.knows_quantified(&state, &vacancy.formula())
        };
        Ok(if holds { vec![] } else { vec![state] })
    }

    pub(super) fn apply_probe_index(
        &mut self,
        mut state: State,
        spec: &ProbeIndexSpec,
        truth: bool,
    ) -> Check<Vec<State>> {
        let rows = spec.rows.sequence(&mut state)?;
        let arena = spec.arena.sequence(&mut state)?;
        let buckets = if let Some(buckets) = spec.buckets {
            buckets.sequence(&mut state)?
        } else {
            rows.clone()
        };
        let whole_rows = spec
            .rejection
            .as_ref()
            .is_some_and(|query| query.whole_rows);
        let initialized = if whole_rows || spec.uniqueness.is_some() {
            rows.length.clone()
        } else {
            self.proof_term(&mut state, &spec.initialized, false)?
        };
        let query = if let Some(rejected) = &spec.rejection {
            let key = rejected.key.sequence(&mut state)?;
            let home = self.proof_term(&mut state, &rejected.home, false)?;
            Some((
                ProbeWindow::at(&state, &key, rejected.key.old)?,
                home,
                rejected.kind,
            ))
        } else {
            None
        };
        let mut goal = ProbeFact {
            rows: ProbeWindow::at(&state, &rows, spec.rows.old)?,
            arena: ProbeWindow::at(&state, &arena, spec.arena.old)?,
            buckets: ProbeWindow::at(
                &state,
                &buckets,
                spec.buckets.map_or(spec.rows.old, |operand| operand.old),
            )?,
            initialized,
            row_type: spec.row_type,
            row_fields: spec.row_fields,
            query,
            unique: spec.uniqueness.is_some(),
            allows_empty_ring: spec.allows_empty_ring,
        };
        if let Some(rank) = spec
            .rejection
            .as_ref()
            .and_then(|query| query.conflict.as_ref())
        {
            let rank = self.proof_term(&mut state, rank, false)?;
            if self.probe_word_conflict(&mut state, &goal, &rank)? {
                return Ok(vec![]);
            }
            return Ok(vec![state]);
        }
        if let Some((first, second)) = spec
            .rejection
            .as_ref()
            .and_then(|query| query.same_row.as_ref())
        {
            let first = self.proof_term(&mut state, first, false)?;
            let second = self.proof_term(&mut state, second, false)?;
            let equality = first.clone().sub(second.clone())?;
            if !self.probe_same_word_row(&mut state, &goal, &first, &second)? {
                return Ok(vec![state]);
            }
            if !truth {
                return Ok(vec![]);
            }
            let opposite = equality.clone().scale(-1)?;
            return Ok(state
                .add_fact(equality)
                .and_then(|path| path.add_fact(opposite))
                .into_iter()
                .collect());
        }
        let one = Linear::constant(1);
        let added = if spec.placement.is_some()
            || spec.rejection.as_ref().is_some_and(|rejection| {
                matches!(
                    rejection.kind,
                    ProbeQueryKind::Rejected | ProbeQueryKind::RowKeys
                ) && rejection.step.is_some()
            }) {
            one.clone()
        } else {
            Linear::constant(0)
        };
        let bound = if spec.rejection.is_some() {
            &buckets.length
        } else {
            &rows.length
        };
        let tail = bound
            .clone()
            .sub(goal.initialized.clone())?
            .sub(added.clone())?;
        for obligation in [&goal.initialized, &tail] {
            if truth {
                let Some(next) = state.add_fact(obligation.clone()) else {
                    return Ok(vec![]);
                };
                state = next;
            } else if !self.cache.search_implication(&state.facts, obligation)? {
                return Ok(vec![state]);
            }
        }
        if truth {
            goal.initialized = goal.initialized.add(added)?;
            let lowered = goal.row_absence().unwrap_or(goal);
            self.remember_probe(&mut state, lowered)?;
            return Ok(vec![state]);
        }

        let proved = if let Some(UniqueKeysProof::Append {
            key,
            previous_count,
        }) = &spec.uniqueness
        {
            let view = key.sequence(&mut state)?;
            let key = ProbeWindow::at(&state, &view, key.old)?;
            let count = self.proof_term(&mut state, previous_count, false)?;
            self.unique_key_append(&mut state, &goal, &key, &count)?
        } else if let Some(UniqueKeysProof::Refresh { changed }) = &spec.uniqueness {
            let changed = self.proof_term(&mut state, changed, false)?;
            self.probe_refresh(&mut state, &goal, &changed)?
        } else if let Some(changed) = &spec.refresh {
            let changed = self.proof_term(&mut state, changed, false)?;
            self.probe_refresh(&mut state, &goal, &changed)?
        } else if let Some(placement) = &spec.placement {
            let hash = self.proof_term(&mut state, &placement.hash, false)?;
            let home = self.proof_term(&mut state, &placement.home, false)?;
            let position = self.proof_term(&mut state, &placement.position, false)?;
            let entry = self.read_record_point(
                &mut state,
                goal.rows.point.advance(&goal.initialized)?,
                spec.row_type,
            )?;
            let [offset, length] = spec.row_fields;
            let offset = state
                .unpack(entry[offset..offset + 1].to_vec(), WORD)?
                .integer()?;
            let length = state
                .unpack(entry[length..length + 1].to_vec(), WORD)?
                .integer()?;
            self.probe_placement(
                &state,
                &goal,
                &Placement {
                    hash,
                    home,
                    position,
                    offset,
                    length,
                },
            )?
        } else if let Some((slot, witness)) = spec
            .rejection
            .as_ref()
            .and_then(|rejection| rejection.step.as_ref())
        {
            let slot = self.proof_term(&mut state, slot, false)?;
            let witness = self.proof_term(&mut state, witness, false)?;
            match spec.rejection.as_ref().map(|query| query.kind) {
                Some(ProbeQueryKind::Rejected) => {
                    self.probe_rejected_step(&mut state, &goal, slot, witness)?
                }
                Some(ProbeQueryKind::Stopped) => self.probe_stops(&state, &goal, &slot)?,
                Some(ProbeQueryKind::Absent) => self.probe_absence(&state, &goal, &slot)?,
                Some(ProbeQueryKind::RowKeys) => {
                    let zero = Linear::constant(0);
                    let ready = self.equal_index(&state, &goal.initialized, &zero)?
                        || self.known_probe_index(&state, &goal)?;
                    let Some((key, _, _)) = &goal.query else {
                        return Ok(vec![state]);
                    };
                    ready
                        && self.probe_reject_row(&mut state, &goal, key, &goal.initialized, slot)?
                }
                None => false,
            }
        } else {
            (goal.query.is_none()
                || goal.query.as_ref().is_some_and(|(_, _, kind)| {
                    matches!(kind, ProbeQueryKind::Rejected | ProbeQueryKind::RowKeys)
                }))
                && self.equal_index(&state, &goal.initialized, &Linear::constant(0))?
                || (spec.allows_empty_ring
                    && self.equal_index(&state, &goal.buckets.extent, &Linear::constant(0))?)
                || self.known_probe_index(&state, &goal)?
        };
        Ok(if proved { vec![] } else { vec![state] })
    }

    fn probe_word_conflict(
        &mut self,
        state: &mut State,
        goal: &ProbeFact,
        rank: &Linear,
    ) -> Check<bool> {
        Ok(self.known_probe_index(state, goal)? && self.probe_matches_word(state, goal, rank)?)
    }

    fn probe_same_word_row(
        &mut self,
        state: &mut State,
        goal: &ProbeFact,
        first: &Linear,
        second: &Linear,
    ) -> Check<bool> {
        if self.equal_index(state, first, second)? {
            return Ok(true);
        }
        let unique = ProbeFact {
            unique: true,
            query: None,
            ..goal.clone()
        };
        Ok(self.known_probe_index(state, &unique)?
            && self.probe_matches_word(state, goal, first)?
            && self.probe_matches_word(state, goal, second)?)
    }

    fn probe_matches_word(
        &mut self,
        state: &mut State,
        goal: &ProbeFact,
        rank: &Linear,
    ) -> Check<bool> {
        let Some((key, _, ProbeQueryKind::RowKeys)) = &goal.query else {
            return Ok(false);
        };
        if !self.cache.search_implication(&state.facts, rank)?
            || !self.cache.search_implication(
                &state.facts,
                &goal
                    .initialized
                    .clone()
                    .sub(rank.clone())?
                    .sub(Linear::constant(1))?,
            )?
        {
            return Ok(false);
        }
        let row = self.read_record_point(state, goal.rows.point.advance(rank)?, goal.row_type)?;
        let [offset, length] = goal.row_fields;
        let offset = state
            .unpack(row[offset..offset + 1].to_vec(), WORD)?
            .integer()?;
        let length = state
            .unpack(row[length..length + 1].to_vec(), WORD)?
            .integer()?;
        Ok(self.equal_index(state, &length, &key.extent)?
            && self.cache.search_implication(&state.facts, &offset)?
            && self.cache.search_implication(
                &state.facts,
                &goal
                    .arena
                    .extent
                    .clone()
                    .sub(offset.clone().add(length.clone())?)?,
            )?
            && self.range_holds(
                state,
                &RangeEquality {
                    kind: RangeKind::Bytes,
                    destination: goal.arena.point.advance(&offset)?,
                    source: key.point.clone(),
                    count: length,
                },
            )?)
    }

    fn remember_probe(&mut self, state: &mut State, fact: ProbeFact) -> Check<()> {
        if fact.unique {
            return self.admit_closed_claim(state, fact.row_uniqueness());
        }
        if let Some(prefix) = fact
            .row_rejection_prefix()
            .or_else(|| fact.cyclic_rejection())
        {
            return self.admit_closed_claim(state, prefix);
        }
        let reachability = fact
            .index_reachability()
            .ok_or("invalid index snapshot origin")?;
        self.admit_closed_claim(state, reachability)
    }

    fn known_probe_index(&mut self, state: &State, goal: &ProbeFact) -> Check<bool> {
        if let Some(absence) = goal.row_absence() {
            return self.known_probe_index(state, &absence);
        }
        if goal.unique {
            if self.knows_quantified(state, &goal.row_uniqueness()) {
                return Ok(true);
            }
            for previous in Self::uniqueness_origins(state, goal) {
                self.step()?;
                if self.equal_index(state, &previous.initialized, &goal.initialized)?
                    && self.rebased_probe_index(state, &previous, goal)?
                {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        if let Some(prefix) = goal.row_rejection_prefix() {
            return self.known_row_rejection_prefix(state, goal, &prefix);
        }
        if let Some(prefix) = goal.cyclic_rejection() {
            return Ok(self.knows_quantified(state, &prefix));
        }
        if let Some(reachability) = goal.index_reachability()
            && self.knows_quantified(state, &reachability)
        {
            return Ok(true);
        }
        for known in Self::index_origins(state, goal) {
            self.step()?;
            if (known.buckets == goal.buckets
                || self.probe_same_buckets(state, &known.buckets, &goal.buckets)?)
                && (!known.allows_empty_ring
                    || goal.allows_empty_ring
                    || self.probe_ring_nonempty(state, &goal.buckets)?)
                && known.row_type == goal.row_type
                && known.row_fields == goal.row_fields
                && self.equal_index(state, &known.initialized, &goal.initialized)?
                && (known.rows == goal.rows && known.arena == goal.arena
                    || self.rebased_probe_index(state, &known, goal)?)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn index_origins<'a>(
        state: &'a State,
        goal: &'a ProbeFact,
    ) -> impl Iterator<Item = ProbeFact> + 'a {
        state
            .quantified
            .iter()
            .filter_map(|fact| fact.positive_formula())
            .filter_map(|formula| goal.index_origin(formula))
    }

    fn known_row_rejection_prefix(
        &mut self,
        state: &State,
        goal: &ProbeFact,
        prefix: &LogicalBody,
    ) -> Check<bool> {
        if self.knows_quantified(state, prefix) {
            return Ok(true);
        }
        for formula in state
            .quantified
            .iter()
            .filter_map(|fact| fact.positive_formula())
        {
            self.step()?;
            if let Some(prior) = goal.row_prefix_origin(formula)
                && self.equal_index(state, &prior.initialized, &goal.initialized)?
                && self.has_admitted_old_rows(state, &prior)?
                && (self.rebased_probe_index(state, &prior, goal)?
                    || self.rebased_row_keys_after_count(state, &prior, goal)?)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn rebased_row_keys_after_count(
        &mut self,
        state: &State,
        previous: &ProbeFact,
        current: &ProbeFact,
    ) -> Check<bool> {
        let Ty::Aggregate { id, words } = current.row_type else {
            return Ok(false);
        };
        if previous.rows.point.version == current.rows.point.version
            || previous.rows.point.index != current.rows.point.index
            || !self.equal_index(state, &previous.rows.extent, &current.rows.extent)?
            || !self.equal_index(state, &current.initialized, &current.rows.extent)?
            || !self.probe_same_arena(state, &previous.arena, &current.arena)?
        {
            return Ok(false);
        }
        let row = Element::Record { id, words };
        let frames = self.aligned_frame_parts(
            state,
            current.rows.point.version,
            previous.rows.point.version,
            row,
        )?;
        let initial_change = std::iter::once(Linear::constant(0));
        let changes = frames.into_iter().filter_map(|span| {
            (span.start.index == current.rows.point.index).then_some(span.count)
        });
        for at in initial_change.chain(changes) {
            let end = at.clone().add(Linear::constant(1))?;
            let tail = current.initialized.clone().sub(end.clone())?;
            if !self.cache.search_implication(&state.facts, &at)?
                || !self.cache.search_implication(&state.facts, &tail)?
                || !self.aligned_frame_holds(
                    state,
                    SequenceSpan {
                        start: current.rows.point.advance(&end)?,
                        count: tail,
                    },
                    previous.rows.point.version,
                    row,
                )?
            {
                continue;
            }
            let mut path = state.clone();
            let old = self.read_record_point(
                &mut path,
                previous.rows.point.advance(&at)?,
                current.row_type,
            )?;
            let new = self.read_record_point(
                &mut path,
                current.rows.point.advance(&at)?,
                current.row_type,
            )?;
            let mut same_spelling = true;
            for field in current.row_fields {
                let left = path
                    .unpack(old[field..field + 1].to_vec(), WORD)?
                    .integer()?;
                let right = path
                    .unpack(new[field..field + 1].to_vec(), WORD)?
                    .integer()?;
                same_spelling &= self.equal_index(&path, &left, &right)?;
            }
            if same_spelling {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn probe_same_arena(
        &mut self,
        state: &State,
        before: &ProbeWindow,
        after: &ProbeWindow,
    ) -> Check<bool> {
        if before.point.index != after.point.index
            || !self.equal_index(state, &before.extent, &after.extent)?
        {
            return Ok(false);
        }
        Ok(before.point.version == after.point.version
            || self.aligned_frame_holds(
                state,
                SequenceSpan {
                    start: after.point.clone(),
                    count: after.extent.clone(),
                },
                before.point.version,
                Element::Unsigned(8),
            )?)
    }

    fn uniqueness_origins<'a>(
        state: &'a State,
        goal: &'a ProbeFact,
    ) -> impl Iterator<Item = ProbeFact> + 'a {
        state
            .quantified
            .iter()
            .filter_map(|fact| fact.positive_formula())
            .filter_map(|formula| goal.uniqueness_origin(formula))
    }

    fn has_admitted_old_rows(&mut self, state: &State, known: &ProbeFact) -> Check<bool> {
        for proof in Self::uniqueness_origins(state, known) {
            self.step()?;
            if proof.rows == known.rows
                && proof.arena == known.arena
                && self.cache.search_implication(
                    &state.facts,
                    &proof.initialized.clone().sub(known.initialized.clone())?,
                )?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn probe_ring_nonempty(&mut self, state: &State, buckets: &ProbeWindow) -> Check<bool> {
        self.cache.search_implication(
            &state.facts,
            &buckets.extent.clone().sub(Linear::constant(1))?,
        )
    }

    fn probe_same_buckets(
        &mut self,
        state: &State,
        before: &ProbeWindow,
        after: &ProbeWindow,
    ) -> Check<bool> {
        if before.point.index != after.point.index
            || !self.equal_index(state, &before.extent, &after.extent)?
        {
            return Ok(false);
        }
        Ok(before.point.version == after.point.version
            || self.aligned_frame_holds(
                state,
                SequenceSpan {
                    start: after.point.clone(),
                    count: after.extent.clone(),
                },
                before.point.version,
                Element::Unsigned(64),
            )?)
    }

    fn rebased_probe_index(
        &mut self,
        state: &State,
        previous: &ProbeFact,
        current: &ProbeFact,
    ) -> Check<bool> {
        let Ty::Aggregate { id, words } = current.row_type else {
            return Ok(false);
        };
        if previous.rows.point.index != current.rows.point.index
            || previous.arena.point.index != current.arena.point.index
            || !self.cache.search_implication(
                &state.facts,
                &current
                    .arena
                    .extent
                    .clone()
                    .sub(previous.arena.extent.clone())?,
            )?
        {
            return Ok(false);
        }
        Ok((previous.rows.point.version == current.rows.point.version
            || self.aligned_frame_holds(
                state,
                SequenceSpan {
                    start: current.rows.point.clone(),
                    count: current.initialized.clone(),
                },
                previous.rows.point.version,
                Element::Record { id, words },
            )?)
            && (previous.arena.point.version == current.arena.point.version
                || self.aligned_frame_holds(
                    state,
                    SequenceSpan {
                        start: current.arena.point.clone(),
                        count: previous.arena.extent.clone(),
                    },
                    previous.arena.point.version,
                    Element::Unsigned(8),
                )?))
    }

    fn probe_refresh(
        &mut self,
        state: &mut State,
        goal: &ProbeFact,
        changed: &Linear,
    ) -> Check<bool> {
        let end = changed.clone().add(Linear::constant(1))?;
        let after = goal.initialized.clone().sub(end.clone())?;
        let Ty::Aggregate { id, words } = goal.row_type else {
            return Ok(false);
        };
        if !self.cache.search_implication(&state.facts, changed)?
            || !self.cache.search_implication(&state.facts, &after)?
        {
            return Ok(false);
        }
        let prior_facts: Vec<_> = if goal.unique {
            Self::uniqueness_origins(state, goal).collect()
        } else {
            Self::index_origins(state, goal).collect()
        };
        for previous in prior_facts {
            self.step()?;
            if previous.unique != goal.unique
                || previous.query.is_some()
                || previous.allows_empty_ring
                    && !goal.allows_empty_ring
                    && !self.probe_ring_nonempty(state, &goal.buckets)?
                || previous.rows.point.version == goal.rows.point.version
                || previous.rows.point.index != goal.rows.point.index
                || previous.arena != goal.arena
                || previous.row_type != goal.row_type
                || previous.row_fields != goal.row_fields
                || !goal.unique && previous.buckets != goal.buckets
                || !self.equal_index(state, &previous.initialized, &goal.initialized)?
            {
                continue;
            }
            let element = Element::Record { id, words };
            if !self.aligned_frame_holds(
                state,
                SequenceSpan {
                    start: goal.rows.point.clone(),
                    count: changed.clone(),
                },
                previous.rows.point.version,
                element,
            )? || !self.aligned_frame_holds(
                state,
                SequenceSpan {
                    start: goal.rows.point.advance(&end)?,
                    count: after.clone(),
                },
                previous.rows.point.version,
                element,
            )? {
                continue;
            }
            let former = self.read_record_point(
                state,
                previous.rows.point.advance(changed)?,
                goal.row_type,
            )?;
            let newer =
                self.read_record_point(state, goal.rows.point.advance(changed)?, goal.row_type)?;
            let mut spelling = true;
            for field in goal.row_fields {
                let old = state
                    .unpack(former[field..field + 1].to_vec(), WORD)?
                    .integer()?;
                let current = state
                    .unpack(newer[field..field + 1].to_vec(), WORD)?
                    .integer()?;
                spelling &= self.equal_index(state, &old, &current)?;
            }
            if spelling && self.retain_proof_after_row_refresh(state, &previous, goal, changed)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn unique_key_append(
        &mut self,
        state: &mut State,
        current: &ProbeFact,
        key: &ProbeWindow,
        count: &Linear,
    ) -> Check<bool> {
        let end = count.clone().add(Linear::constant(1))?;
        if !self.cache.search_implication(&state.facts, count)?
            || !self.equal_index(state, &current.rows.extent, &end)?
        {
            return Ok(false);
        }
        let row =
            self.read_record_point(state, current.rows.point.advance(count)?, current.row_type)?;
        let [offset, length] = current.row_fields;
        let offset = state
            .unpack(row[offset..offset + 1].to_vec(), WORD)?
            .integer()?;
        let length = state
            .unpack(row[length..length + 1].to_vec(), WORD)?
            .integer()?;
        if !self.cache.search_implication(&state.facts, &offset)?
            || !self.cache.search_implication(
                &state.facts,
                &current
                    .arena
                    .extent
                    .clone()
                    .sub(offset.clone().add(length.clone())?)?,
            )?
            || !self.equal_index(state, &length, &key.extent)?
            || !self.range_holds(
                state,
                &RangeEquality {
                    kind: RangeKind::Bytes,
                    destination: current.arena.point.advance(&offset)?,
                    source: key.point.clone(),
                    count: length,
                },
            )?
        {
            return Ok(false);
        }
        if self.equal_index(state, count, &Linear::constant(0))? {
            return self.prove_appended_word_uniqueness(state, None, current, key, count);
        }
        let prefix = ProbeFact {
            initialized: count.clone(),
            ..current.clone()
        };
        let prior_facts: Vec<_> = Self::uniqueness_origins(state, current).collect();
        for prior in prior_facts {
            if !self.equal_index(state, &prior.initialized, count)?
                || !self.rebased_probe_index(state, &prior, &prefix)?
            {
                continue;
            }
            let missing = ProbeFact {
                buckets: prior.rows.clone(),
                query: Some((key.clone(), Linear::constant(0), ProbeQueryKind::RowKeys)),
                unique: false,
                ..prior.clone()
            };
            if self.known_probe_index(state, &missing)?
                && self.prove_appended_word_uniqueness(state, Some(&prior), current, key, count)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn probe_placement(
        &mut self,
        state: &State,
        goal: &ProbeFact,
        placed: &Placement,
    ) -> Check<bool> {
        let one = Linear::constant(1);
        let zero = Linear::constant(0);
        let slot_end = placed.position.clone().add(one.clone())?;
        let byte_end = placed.offset.clone().add(placed.length.clone())?;
        for bound in [
            placed.home.clone(),
            placed.position.clone(),
            goal.buckets
                .extent
                .clone()
                .sub(placed.home.clone())?
                .sub(one.clone())?,
            goal.buckets.extent.clone().sub(slot_end.clone())?,
            placed.offset.clone(),
            placed.length.clone(),
            goal.arena.extent.clone().sub(byte_end)?,
        ] {
            if !self.cache.search_implication(&state.facts, &bound)? {
                return Ok(false);
            }
        }
        let bucket = goal.buckets.point.advance(&placed.position)?;
        let Some(marker) = self.observed_storage_point(state, &bucket, WORD)? else {
            return Ok(false);
        };
        if !self.equal_index(state, &marker, &goal.initialized.clone().add(one.clone())?)?
            || !self.probe_home_is_remainder(state, placed, &goal.buckets.extent)?
            || !self.fold_holds(
                state,
                &FoldEvidence {
                    point: goal.arena.point.advance(&placed.offset)?,
                    count: placed.length.clone(),
                    initial: Linear::constant(14695981039346656037),
                    radix: 1,
                    alphabet: FoldAlphabet::Fnv1a64,
                    expected: placed.hash.clone(),
                },
            )?
        {
            return Ok(false);
        }
        for older in Self::index_origins(state, goal) {
            self.step()?;
            if older.rows != goal.rows
                || older.arena != goal.arena
                || older.row_type != goal.row_type
                || older.row_fields != goal.row_fields
                || older.buckets.point.version == goal.buckets.point.version
                || older.buckets.point.index != goal.buckets.point.index
                || !self.equal_index(state, &older.buckets.extent, &goal.buckets.extent)?
                || !self.equal_index(state, &older.initialized, &goal.initialized)?
            {
                continue;
            }
            let before = older.buckets.point.advance(&placed.position)?;
            let vacancy = ResolvedVacancy {
                buckets: older.buckets.clone(),
                hash: placed.hash.clone(),
                position: placed.position.clone(),
            };
            let certified = self.knows_quantified(state, &vacancy.formula());
            let direct = if certified {
                false
            } else if let Some(value) = self.observed_storage_point(state, &before, WORD)? {
                self.equal_index(state, &value, &zero)?
                    && self.open_probe_path(state, &older.buckets, placed)?
            } else {
                false
            };
            if (certified || direct)
                && self.aligned_frame_holds(
                    state,
                    SequenceSpan {
                        start: goal.buckets.point.clone(),
                        count: placed.position.clone(),
                    },
                    older.buckets.point.version,
                    Element::Unsigned(64),
                )?
                && self.aligned_frame_holds(
                    state,
                    SequenceSpan {
                        start: goal.buckets.point.advance(&slot_end)?,
                        count: goal.buckets.extent.clone().sub(slot_end.clone())?,
                    },
                    older.buckets.point.version,
                    Element::Unsigned(64),
                )?
            {
                return Ok(self.retain_preexisting_markers(
                    state,
                    &older,
                    goal,
                    &placed.position,
                )? && self
                    .establish_index_marker(state, goal, placed, &marker, &vacancy)?);
            }
        }
        Ok(false)
    }

    fn establish_index_marker(
        &mut self,
        state: &State,
        goal: &ProbeFact,
        placed: &Placement,
        marker: &Linear,
        vacancy: &ResolvedVacancy,
    ) -> Check<bool> {
        let Some(LogicalBody::Quantify {
            existential: false,
            body,
            ..
        }) = goal.index_reachability()
        else {
            return Ok(false);
        };
        let row = close_quantified_body(&body, std::slice::from_ref(&goal.initialized));
        let LogicalBody::And(valid, witness) = row else {
            return Ok(false);
        };
        let LogicalBody::Quantify {
            existential: true,
            body,
            ..
        } = *witness
        else {
            return Ok(false);
        };
        let reached = close_quantified_body(&body, std::slice::from_ref(&placed.position));
        let LogicalBody::And(value, path) = &reached else {
            return Ok(false);
        };
        let LogicalBody::Compare(Comparison::Equal, selected, _) = value.as_ref() else {
            return Ok(false);
        };
        let LogicalBody::If(direct, _, _) = path.as_ref() else {
            return Ok(false);
        };
        let LogicalBody::Compare(Comparison::GreaterEqual, _, model_home) = direct.as_ref() else {
            return Ok(false);
        };
        let LogicalBody::If(_, vacant, _) = vacancy.formula() else {
            return Ok(false);
        };
        let LogicalBody::And(old_cell, old_path) = vacant.as_ref() else {
            return Ok(false);
        };
        let scopes = self.apply_historical_fingerprint(
            state.clone(),
            goal.arena.point.advance(&placed.offset)?,
            placed.length.clone(),
            placed.hash.clone(),
            true,
        )?;
        for mut scope in scopes {
            if !self.implies_closed_claim(&scope, &valid)? {
                return Ok(false);
            }
            let modeled = self.eval_quantified_term(&mut scope, model_home, &[])?;
            if !self.equal_index(&scope, &modeled, &placed.home)?
                && !self.integer_operations_equal(&scope, &modeled, &placed.home)?
            {
                return Ok(false);
            }
            let equality = modeled.sub(placed.home.clone())?;
            scope.facts.push(equality.clone());
            scope.facts.push(equality.scale(-1)?);
            // Both observations select the same versioned slot. The
            // stored observation may use an affine-equal physical index.
            let actual = self.eval_quantified_term(&mut scope, selected, &[])?;
            let same = actual.sub(marker.clone())?;
            scope.facts.push(same.clone());
            scope.facts.push(same.scale(-1)?);
            if !self.implies_closed_claim(&scope, value)? {
                return Ok(false);
            }
            // Placement selected this exact old vacancy before checking
            // the disjoint write frames. Open its two obligations now.
            for empty in self.assume_quantified(scope, old_cell, &[], true)? {
                for open in self.assume_quantified(empty, old_path, &[], true)? {
                    if !self.retain_marker_path(
                        open,
                        &vacancy.buckets,
                        &goal.buckets,
                        &vacancy.position,
                        old_path,
                        path,
                    )? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    fn open_probe_path(
        &mut self,
        state: &State,
        previous: &ProbeWindow,
        placed: &Placement,
    ) -> Check<bool> {
        let displacement = placed.position.clone().sub(placed.home.clone())?;
        let home = previous.point.advance(&placed.home)?;
        if self.cache.search_implication(&state.facts, &displacement)? {
            return self.positive_slot_span_holds(state, home, displacement);
        }
        let before_home = placed
            .home
            .clone()
            .sub(placed.position.clone())?
            .sub(Linear::constant(1))?;
        let tail = previous.extent.clone().sub(placed.home.clone())?;
        Ok(self.cache.search_implication(&state.facts, &before_home)?
            && self.positive_slot_span_holds(state, home, tail)?
            && self.positive_slot_span_holds(
                state,
                previous.point.clone(),
                placed.position.clone(),
            )?)
    }

    fn probe_rejected_step(
        &mut self,
        state: &mut State,
        goal: &ProbeFact,
        slot: Linear,
        witness: Linear,
    ) -> Check<bool> {
        let Some((key, home, _)) = &goal.query else {
            return Ok(false);
        };
        let one = Linear::constant(1);
        let zero = Linear::constant(0);
        if !self.probe_slot_matches(state, goal, home, &slot)?
            || !self.equal_index(state, &goal.initialized, &zero)?
                && !self.known_probe_index(state, goal)?
        {
            return Ok(false);
        }
        let Some(marker) =
            self.observed_storage_point(state, &goal.buckets.point.advance(&slot)?, WORD)?
        else {
            return Ok(false);
        };
        let row = marker.clone().sub(one.clone())?;
        if !self.cache.search_implication(&state.facts, &row)? {
            return Ok(false);
        }
        if self.cache.search_implication(
            &state.facts,
            &marker
                .clone()
                .sub(goal.rows.extent.clone())?
                .sub(one.clone())?,
        )? {
            return Ok(true);
        }
        if !self
            .cache
            .search_implication(&state.facts, &goal.rows.extent.clone().sub(marker)?)?
        {
            return Ok(false);
        }
        self.probe_reject_row(state, goal, key, &row, witness)
    }

    fn probe_reject_row(
        &mut self,
        state: &mut State,
        goal: &ProbeFact,
        key: &ProbeWindow,
        row: &Linear,
        witness: Linear,
    ) -> Check<bool> {
        self.implies_claim_with_witness(state, &goal.row_nonmatch(key), row, witness)
    }

    fn probe_slot_matches(
        &mut self,
        state: &State,
        goal: &ProbeFact,
        home: &Linear,
        slot: &Linear,
    ) -> Check<bool> {
        let one = Linear::constant(1);
        let tail = goal.buckets.extent.clone().sub(home.clone())?;
        for bound in [
            home.clone(),
            tail.clone().sub(one.clone())?,
            slot.clone(),
            goal.buckets
                .extent
                .clone()
                .sub(slot.clone())?
                .sub(one.clone())?,
        ] {
            if !self.cache.search_implication(&state.facts, &bound)? {
                return Ok(false);
            }
        }
        let before_wrap = tail.clone().sub(goal.initialized.clone())?.sub(one)?;
        let expected = if self.cache.search_implication(&state.facts, &before_wrap)? {
            home.clone().add(goal.initialized.clone())?
        } else {
            let wrapped = goal.initialized.clone().sub(tail)?;
            if !self.cache.search_implication(&state.facts, &wrapped)? {
                return Ok(false);
            }
            wrapped
        };
        self.equal_index(state, slot, &expected)
    }

    fn probe_stops(&mut self, state: &State, goal: &ProbeFact, slot: &Linear) -> Check<bool> {
        let Some((key, home, _)) = &goal.query else {
            return Ok(false);
        };
        let zero = Linear::constant(0);
        let prefix = ProbeFact {
            query: Some((key.clone(), home.clone(), ProbeQueryKind::Rejected)),
            ..goal.clone()
        };
        if !self.equal_index(state, &goal.initialized, &zero)?
            && !self.known_probe_index(state, &prefix)?
        {
            return Ok(false);
        }
        if self.equal_index(state, &goal.initialized, &goal.buckets.extent)? {
            return Ok(true);
        }
        let left = goal
            .buckets
            .extent
            .clone()
            .sub(goal.initialized.clone())?
            .sub(Linear::constant(1))?;
        if !self.cache.search_implication(&state.facts, &left)?
            || !self.probe_slot_matches(state, goal, home, slot)?
        {
            return Ok(false);
        }
        let Some(marker) =
            self.observed_storage_point(state, &goal.buckets.point.advance(slot)?, WORD)?
        else {
            return Ok(false);
        };
        self.equal_index(state, &marker, &zero)
    }

    // Equal key bytes determine the same FNV fold and home. The maintained
    // marker must be visited before the zero or within the complete ring.
    // A stopped rejected prefix therefore rules out every matching row.
    fn probe_absence(&mut self, state: &State, goal: &ProbeFact, hash: &Linear) -> Check<bool> {
        let Some((key, home, _)) = &goal.query else {
            return Ok(false);
        };
        let zero = Linear::constant(0);
        if self.equal_index(state, &goal.rows.extent, &zero)? {
            return Ok(true);
        }
        let index = ProbeFact {
            query: None,
            initialized: goal.rows.extent.clone(),
            ..goal.clone()
        };
        if !self.known_probe_index(state, &index)? {
            return Ok(false);
        }
        if self.equal_index(state, &goal.buckets.extent, &zero)? {
            return Ok(true);
        }
        let stopped = ProbeFact {
            query: Some((key.clone(), home.clone(), ProbeQueryKind::Stopped)),
            ..goal.clone()
        };
        let Some(operation) = self.integer_operations.get(home).cloned() else {
            return Ok(false);
        };
        if operation.operator != Binary::Modulo
            || operation.width != 64
            || !self.equal_index(state, &operation.left, hash)?
            || !self.equal_index(state, &operation.right, &goal.buckets.extent)?
            || !self.known_probe_index(state, &stopped)?
        {
            return Ok(false);
        }
        let fingerprint = self.fold_holds(
            state,
            &FoldEvidence {
                point: key.point.clone(),
                count: key.extent.clone(),
                initial: Linear::constant(14695981039346656037),
                radix: 1,
                alphabet: FoldAlphabet::Fnv1a64,
                expected: hash.clone(),
            },
        )?;
        Ok(fingerprint && self.prove_stopped_exclusion(state, &stopped, &index, key, hash)?)
    }

    fn probe_home_is_remainder(
        &mut self,
        state: &State,
        placed: &Placement,
        extent: &Linear,
    ) -> Check<bool> {
        let Some(operation) = self.integer_operations.get(&placed.home).cloned() else {
            return Ok(false);
        };
        Ok(operation.operator == Binary::Modulo
            && operation.width == 64
            && self.equal_index(state, &operation.left, &placed.hash)?
            && self.equal_index(state, &operation.right, extent)?)
    }
}
