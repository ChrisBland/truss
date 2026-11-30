// Copyright Bret Taylor

//! Portable proof steps reconstructed from the approved caller and contract sources.

use std::cell::{Cell, RefCell};

use crate::{
    ir::{Binary, Element, Ty},
    package::LoadedBinding,
    proof::{
        Comparison, PrefixProjection, QuantifiedAction, QuantifiedArgument, QuantifiedBody,
        QuantifiedClaim, QuantifiedPlace, QuantifiedSequence, QuantifiedTerm, Term,
    },
};

const LOGIC_TRACE: &[u8; 8] = b"TRCLDG\x01\0";
type ModelTerm = QuantifiedTerm<Term, QuantifiedPlace>;
type ModelSequence = QuantifiedSequence<Term, QuantifiedPlace>;
type ModelFormula = QuantifiedBody<Term, QuantifiedPlace>;

pub(crate) fn has_logic(steps: &[u8]) -> bool {
    steps.starts_with(LOGIC_TRACE)
}

pub(crate) struct Trace<'a> {
    bindings: &'a [LoadedBinding],
    current: RefCell<Option<Group>>,
    groups: RefCell<Vec<Group>>,
    logical: Cell<bool>,
}

struct Group {
    owner: Wire,
    steps: Vec<Wire>,
}

pub(crate) enum ModelArgument<'a> {
    Place(usize, Option<usize>, bool),
    Erased(usize),
    Integer(&'a ModelTerm),
    Sequence(&'a ModelSequence),
}

#[repr(u8)]
pub(crate) enum ModelDeclaration {
    Predicate = 2,
    Lemma = 3,
    IntegerFunction = 4,
}

impl<'a> Trace<'a> {
    pub(crate) fn new(bindings: &'a [LoadedBinding]) -> Self {
        Self {
            bindings,
            current: RefCell::new(None),
            groups: RefCell::new(Vec::new()),
            logical: Cell::new(false),
        }
    }

    pub(crate) fn begin_caller(&self, name: &str) {
        let mut owner = Wire(vec![1]);
        owner.text(name);
        self.begin(owner);
    }

    pub(crate) fn begin_declaration(&self, binding: usize, name: &str, kind: ModelDeclaration) {
        if self.bindings[binding].declaring.is_none() {
            let mut owner = Wire(vec![kind as u8]);
            self.contract(&mut owner, binding);
            owner.text(name);
            self.begin(owner);
        }
    }

    fn begin(&self, owner: Wire) {
        debug_assert!(self.current.borrow().is_none());
        self.current.replace(Some(Group {
            owner,
            steps: Vec::new(),
        }));
    }

    pub(crate) fn finish(&self) {
        if let Some(group) = self.current.take()
            && !group.steps.is_empty()
        {
            self.groups.borrow_mut().push(group);
        }
    }

    pub(crate) fn model<'b>(
        &self,
        binding: usize,
        name: &str,
        arguments: impl ExactSizeIterator<Item = ModelArgument<'b>>,
        application: bool,
        rank: Option<&Term>,
    ) -> Result<(), String> {
        let mut current = self.current.borrow_mut();
        let Some(group) = current.as_mut() else {
            return Ok(());
        };
        let arguments: Vec<_> = arguments.collect();
        let erased = arguments
            .iter()
            .any(|argument| matches!(argument, ModelArgument::Erased(_)));
        let logical = arguments.iter().any(|argument| {
            matches!(
                argument,
                ModelArgument::Integer(_) | ModelArgument::Sequence(_)
            )
        });
        let mut step = Wire(vec![match (application, erased, logical) {
            (false, _, true) => 9,
            (true, _, true) => 10,
            (false, false, false) => 1,
            (true, false, false) => 2,
            (false, true, false) => 5,
            (true, true, false) => 6,
        }]);
        self.contract(&mut step, binding);
        step.text(name);
        step.natural(arguments.len());
        for argument in arguments {
            match argument {
                ModelArgument::Place(local, offset, entry) => {
                    if erased || logical {
                        step.0.push(0);
                    }
                    step.natural(local);
                    step.0
                        .push(2 * u8::from(entry) + u8::from(offset.is_some()));
                    if let Some(offset) = offset {
                        step.natural(offset);
                    }
                }
                ModelArgument::Erased(slot) => {
                    step.0.push(1);
                    step.natural(slot);
                }
                ModelArgument::Integer(value) => {
                    step.0.push(2);
                    self.logical_term(&mut step, value)?;
                }
                ModelArgument::Sequence(value) => {
                    step.0.push(3);
                    self.logical_sequence(&mut step, value)?;
                }
            }
        }
        if application {
            step.0.push(u8::from(rank.is_some()));
            if let Some(rank) = rank {
                step.term(rank);
            }
        }
        group.steps.push(step);
        if logical {
            self.logical.set(true);
        }
        Ok(())
    }

    pub(crate) fn erased_call(&self, path: &[String], bindings: crate::ir::ErasedCallBindings) {
        let mut current = self.current.borrow_mut();
        let Some(group) = current.as_mut() else {
            return;
        };
        let mut step = Wire(vec![7]);
        step.natural(path.len());
        for part in path {
            step.text(part);
        }
        for binding in [bindings.argument, bindings.result] {
            step.0.push(u8::from(binding.is_some()));
            if let Some(slot) = binding {
                step.natural(slot);
            }
        }
        group.steps.push(step);
    }

    pub(crate) fn erased_declaration(
        &self,
        kind: u8,
        slot: usize,
        length: Option<&Term>,
        divisor: Option<u64>,
    ) {
        let mut current = self.current.borrow_mut();
        let Some(group) = current.as_mut() else {
            return;
        };
        let mut step = Wire(vec![8, kind]);
        step.natural(slot);
        step.0.push(u8::from(length.is_some()));
        if let Some(length) = length {
            step.term(length);
        }
        step.0.push(u8::from(divisor.is_some()));
        if let Some(divisor) = divisor {
            step.0.extend_from_slice(&divisor.to_le_bytes());
        }
        group.steps.push(step);
    }

    pub(crate) fn witness(&self, introduce: bool, bound: &Term, witness: &Term) {
        let mut current = self.current.borrow_mut();
        let Some(group) = current.as_mut() else {
            return;
        };
        let mut step = Wire(vec![if introduce { 4 } else { 3 }]);
        step.term(bound);
        step.term(witness);
        group.steps.push(step);
    }

    pub(crate) fn quantified(&self, claim: &QuantifiedClaim) -> Result<(), String> {
        let mut current = self.current.borrow_mut();
        let Some(group) = current.as_mut() else {
            return Ok(());
        };
        let action = match &claim.action {
            QuantifiedAction::Claim | QuantifiedAction::UsingLemma { .. } => return Ok(()),
            QuantifiedAction::Instantiate(_) => 1,
            QuantifiedAction::Witness(_) => 2,
            QuantifiedAction::Eliminate(_) => 3,
            QuantifiedAction::Generalize { .. } => 4,
            QuantifiedAction::OpenExists { .. } => 5,
            QuantifiedAction::Unfold => 6,
        };
        let mut step = Wire(vec![11, action]);
        self.logical_formula(&mut step, &claim.formula)?;
        match &claim.action {
            QuantifiedAction::Instantiate(witnesses) => {
                step.natural(witnesses.len());
                for witness in witnesses {
                    step.term(witness);
                }
            }
            QuantifiedAction::Witness(witness) => step.term(witness),
            QuantifiedAction::Generalize { slot, .. }
            | QuantifiedAction::OpenExists { slot, .. } => step.natural(*slot),
            _ => {}
        }
        group.steps.push(step);
        self.logical.set(true);
        Ok(())
    }

    fn contract(&self, wire: &mut Wire, binding: usize) {
        let binding = &self.bindings[binding];
        wire.text(&binding.contract_scope.0);
        wire.text(&binding.contract_scope.1);
        wire.text(&binding.contract.name);
    }

    fn logical_formula(&self, wire: &mut Wire, formula: &ModelFormula) -> Result<(), String> {
        match formula {
            ModelFormula::Truth(value) => wire.0.extend_from_slice(&[1, u8::from(*value)]),
            ModelFormula::Compare(comparison, left, right) => {
                let comparison = match comparison {
                    Comparison::Equal => 1,
                    Comparison::NotEqual => 2,
                    Comparison::Less => 3,
                    Comparison::LessEqual => 4,
                    Comparison::Greater => 5,
                    Comparison::GreaterEqual => 6,
                };
                wire.0.extend_from_slice(&[2, comparison]);
                self.logical_term(wire, left)?;
                self.logical_term(wire, right)?;
            }
            ModelFormula::And(left, right) | ModelFormula::Or(left, right) => {
                wire.0.push(if matches!(formula, ModelFormula::And(..)) {
                    3
                } else {
                    4
                });
                self.logical_formula(wire, left)?;
                self.logical_formula(wire, right)?;
            }
            ModelFormula::If(test, yes, no) => {
                wire.0.push(5);
                for child in [test, yes, no] {
                    self.logical_formula(wire, child)?;
                }
            }
            ModelFormula::Quantify {
                existential,
                extent,
                body,
            } => {
                wire.0.extend_from_slice(&[6, u8::from(*existential)]);
                self.logical_term(wire, extent)?;
                self.logical_formula(wire, body)?;
            }
        }
        Ok(())
    }

    fn logical_term(&self, wire: &mut Wire, term: &ModelTerm) -> Result<(), String> {
        match term {
            ModelTerm::Free(term) => {
                wire.0.push(1);
                wire.term(term);
            }
            ModelTerm::Bound(slot) => wire.word(2, *slot),
            ModelTerm::Read {
                sequence,
                index,
                ty,
                projection,
            } => {
                wire.0.push(3);
                wire.observation(*sequence)?;
                wire.field_read(*ty, *projection);
                self.logical_term(wire, index)?;
            }
            ModelTerm::SequenceRead {
                sequence,
                index,
                ty,
                projection,
            } => {
                wire.0.push(4);
                self.logical_sequence(wire, sequence)?;
                wire.field_read(*ty, *projection);
                self.logical_term(wire, index)?;
            }
            ModelTerm::SequenceLength(sequence) => {
                wire.0.push(5);
                self.logical_sequence(wire, sequence)?;
            }
            ModelTerm::WordArgument { value, ty } => {
                wire.0.push(6);
                wire.integer_type(*ty);
                self.logical_term(wire, value)?;
            }
            ModelTerm::WordOperation {
                operator,
                width,
                left,
                right,
            } => {
                let operator = match operator {
                    Binary::BitXor => 1,
                    Binary::Multiply => 2,
                    Binary::Modulo => 3,
                    _ => return Err("unsupported caller proof word operation".into()),
                };
                wire.0.extend_from_slice(&[7, operator, *width]);
                self.logical_term(wire, left)?;
                self.logical_term(wire, right)?;
            }
            ModelTerm::RankedCall {
                binding,
                name,
                arguments,
            } => {
                wire.0.push(8);
                self.contract(wire, *binding);
                wire.text(name);
                wire.natural(arguments.len());
                for argument in arguments {
                    match argument {
                        QuantifiedArgument::Integer(value) => {
                            wire.0.push(1);
                            self.logical_term(wire, value)?;
                        }
                        QuantifiedArgument::Sequence(value) => {
                            wire.0.push(2);
                            self.logical_sequence(wire, value)?;
                        }
                    }
                }
            }
            ModelTerm::Add(left, right)
            | ModelTerm::Subtract(left, right)
            | ModelTerm::Multiply(left, right) => {
                wire.0.push(match term {
                    ModelTerm::Add(..) => 9,
                    ModelTerm::Subtract(..) => 10,
                    _ => 11,
                });
                self.logical_term(wire, left)?;
                self.logical_term(wire, right)?;
            }
        }
        Ok(())
    }

    fn logical_sequence(&self, wire: &mut Wire, value: &ModelSequence) -> Result<(), String> {
        match value {
            ModelSequence::View { place, .. } => {
                wire.0.push(1);
                wire.observation(*place)?;
            }
            ModelSequence::Empty { element } => {
                wire.0.push(2);
                wire.sequence_element(*element)?;
            }
            ModelSequence::Singleton { element, value } => {
                wire.0.push(3);
                wire.sequence_element(*element)?;
                self.logical_term(wire, value)?;
            }
            ModelSequence::Update {
                sequence,
                index,
                value,
            } => {
                wire.0.push(4);
                self.logical_sequence(wire, sequence)?;
                self.logical_term(wire, index)?;
                self.logical_term(wire, value)?;
            }
            ModelSequence::Slice {
                sequence,
                first,
                end,
            } => {
                wire.0.push(5);
                self.logical_sequence(wire, sequence)?;
                self.logical_term(wire, first)?;
                self.logical_term(wire, end)?;
            }
            ModelSequence::Concat { left, right } => {
                wire.0.push(6);
                self.logical_sequence(wire, left)?;
                self.logical_sequence(wire, right)?;
            }
        }
        Ok(())
    }

    pub(crate) fn encode(self) -> Vec<u8> {
        debug_assert!(self.current.borrow().is_none());
        let mut groups: Vec<_> = self
            .groups
            .into_inner()
            .into_iter()
            .map(|Group { mut owner, steps }| {
                owner.natural(steps.len());
                for step in steps {
                    owner.field(&step.0);
                }
                owner.0
            })
            .collect();
        // Import, provider, and specialization traversal order is internal
        // to elaboration. Only the order of steps inside a group is meaningful.
        groups.sort_unstable();
        let mut encoded = Wire(if self.logical.get() {
            LOGIC_TRACE.to_vec()
        } else {
            Vec::new()
        });
        encoded.natural(groups.len());
        for group in groups {
            encoded.field(&group);
        }
        encoded.0
    }
}

struct Wire(Vec<u8>);

impl Wire {
    fn natural(&mut self, value: usize) {
        self.0.extend_from_slice(&(value as u64).to_le_bytes());
    }

    fn field(&mut self, field: &[u8]) {
        self.natural(field.len());
        self.0.extend_from_slice(field);
    }

    fn text(&mut self, text: &str) {
        self.field(text.as_bytes());
    }

    fn integer_type(&mut self, ty: Ty) {
        let (signed, width) = match ty {
            Ty::Unsigned(width) => (false, width),
            Ty::Signed(width) => (true, width),
            _ => unreachable!("proof term type was checked as an integer"),
        };
        self.0.extend_from_slice(&[u8::from(signed), width]);
    }

    fn sequence_element(&mut self, element: Element) -> Result<(), String> {
        match element {
            Element::Unsigned(width) => self.0.extend_from_slice(&[1, width]),
            Element::Signed(width) => self.0.extend_from_slice(&[2, width]),
            Element::Record { words, .. } => self.0.extend_from_slice(&[3, words]),
            _ => return Err("unsupported caller proof sequence element".into()),
        }
        Ok(())
    }

    fn observation(&mut self, place: QuantifiedPlace) -> Result<(), String> {
        self.natural(place.local);
        self.0
            .extend_from_slice(&[u8::from(place.old), u8::from(place.field.is_some())]);
        if let Some(offset) = place.field {
            self.natural(offset);
        }
        self.sequence_element(place.element)
    }

    fn field_read(&mut self, ty: Ty, projection: Option<(Ty, usize)>) {
        self.integer_type(ty);
        self.0.push(u8::from(projection.is_some()));
        if let Some((record, offset)) = projection {
            self.natural(record.words());
            self.natural(offset);
        }
    }

    fn word(&mut self, kind: u8, local: usize) {
        self.0.push(kind);
        self.natural(local);
    }

    fn term(&mut self, term: &Term) {
        match term {
            Term::Constant(value) => {
                self.0.push(1);
                self.0.extend_from_slice(&value.to_le_bytes());
            }
            Term::CallCount => self.0.push(16),
            Term::CallReturnSum => self.0.push(18),
            Term::CallCaptureSum => self.0.push(21),
            Term::Local(local) => self.word(2, *local),
            Term::Length(local) => self.word(3, *local),
            Term::CaptureLength(slot) => self.word(19, *slot),
            Term::CaptureQuotient { slot, divisor } => {
                self.word(20, *slot);
                self.0.extend_from_slice(&divisor.to_le_bytes());
            }
            Term::FileExtent(local) => self.word(17, *local),
            Term::StorageCapacity(local) => self.word(4, *local),
            Term::Index { local, index, ty } => {
                self.word(5, *local);
                self.integer_type(*ty);
                self.term(index);
            }
            Term::StorageIndex {
                local,
                storage_offset,
                index,
                element,
            } => {
                self.word(14, *local);
                self.natural(*storage_offset);
                self.integer_type(element.ty());
                self.term(index);
            }
            Term::RecordIndex {
                local,
                storage_offset,
                index,
                record,
                offset,
                ty,
            } => {
                if let Some(storage_offset) = storage_offset {
                    self.word(13, *local);
                    self.natural(*storage_offset);
                } else {
                    self.word(6, *local);
                }
                self.natural(record.words());
                self.natural(*offset);
                self.integer_type(*ty);
                self.term(index);
            }
            Term::LexRank { view, index } => {
                self.word(15, view.keys);
                self.natural(view.bytes);
                self.natural(view.record.words());
                for field in view.fields {
                    self.natural(field);
                }
                self.term(index);
            }
            Term::EntryIndex {
                storage,
                local,
                index,
                projection,
            } => {
                if let Some((offset, _)) = storage {
                    self.word(16, *local);
                    self.natural(*offset);
                } else {
                    self.word(7, *local);
                }
                match *projection {
                    PrefixProjection::Integer(ty) => {
                        self.0.push(1);
                        self.integer_type(ty);
                    }
                    PrefixProjection::Record { offset, ty, record } => {
                        self.0.push(2);
                        self.natural(record.words());
                        self.natural(offset);
                        self.integer_type(ty);
                    }
                    PrefixProjection::StridedByte(stride) => {
                        self.0.push(4);
                        self.0.extend_from_slice(&stride.to_le_bytes());
                    }
                    PrefixProjection::RecordPair {
                        first,
                        second,
                        record,
                        difference,
                    } => {
                        self.0.push(if difference { 5 } else { 3 });
                        self.natural(record.words());
                        for (offset, ty) in [first, second] {
                            self.natural(offset);
                            self.integer_type(ty);
                        }
                    }
                    PrefixProjection::LexRank {
                        record,
                        fields,
                        bytes,
                    } => {
                        self.0.push(6);
                        self.natural(record.words());
                        self.natural(bytes);
                        for field in fields {
                            self.natural(field);
                        }
                    }
                }
                self.term(index);
            }
            Term::Field { local, offset, ty } => {
                self.word(8, *local);
                self.natural(*offset);
                self.integer_type(*ty);
            }
            Term::Old(value) => {
                self.0.push(9);
                self.term(value);
            }
            Term::Add(left, right) | Term::Subtract(left, right) | Term::Multiply(left, right) => {
                self.0.push(match term {
                    Term::Add(..) => 10,
                    Term::Subtract(..) => 11,
                    _ => 12,
                });
                self.term(left);
                self.term(right);
            }
        }
    }
}
