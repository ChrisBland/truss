// Copyright Bret Taylor

//! Interpret the approved typed core with owned storage and scoped borrows.

use std::collections::BTreeMap;

use crate::{
    host::Import,
    ir::{
        AllocationError, Binary, Block, Callee, Element, Expr, ExprKind, OwnedFields, Program,
        Stmt, Ty,
    },
};

use super::{
    Argument, Borrow, Call, Check, EMPTY_ALLOCATION, Event, HEAP_OWNER, HeapAccess, HostEvent,
    MAX_ALLOCATION_BYTES, MAX_DEPTH, MAX_HEAP_REQUESTS, MAX_STEPS, MappingPlan, Outcome, Place,
    Region, StorageWord,
};

#[derive(Clone)]
enum Value {
    Words(Vec<u64>),
    Array(Place),
    Slice(Place),
    Record(Place),
    Region(Option<Place>),
    Storage(TypedStorage),
    PackedStorage(Packed),
}

#[derive(Clone)]
struct TypedStorage {
    place: Option<Place>,
    length: usize,
    capacity: usize,
    element: Element,
}

impl TypedStorage {
    fn initialized(&self) -> Eval<Place> {
        let mut place = Value::Region(self.place.clone()).sequence()?;
        place.width = self.length * element_stride(self.element)?;
        Ok(place)
    }
}

// Scalar fields and the two scalar descriptor words use their ordinary ABI
// positions. Each pointer word keeps its source allocation instead of an address.
#[derive(Clone)]
struct Packed {
    words: Vec<u64>,
    storage: BTreeMap<usize, TypedStorage>,
}

impl Packed {
    fn new(words: Vec<u64>) -> Self {
        Self {
            words,
            storage: BTreeMap::new(),
        }
    }

    fn storage(owner: TypedStorage) -> Self {
        let mut result = Self::new(vec![0, owner.length as u64, owner.capacity as u64]);
        result.storage.insert(0, owner);
        result
    }

    fn tagged_storage(tag: u64, owner: TypedStorage) -> Self {
        let mut result = Self::new(vec![tag, 0, owner.length as u64, owner.capacity as u64]);
        result.storage.insert(1, owner);
        result
    }

    fn project(&self, offset: usize, ty: Ty) -> Eval<Value> {
        let end = offset
            .checked_add(ty.words())
            .ok_or("source field extent overflows")?;
        let words = self
            .words
            .get(offset..end)
            .ok_or("source projection exceeds its layout")?;
        let mut field = Self::new(words.to_vec());
        for (&position, owner) in &self.storage {
            if position >= end || position + 3 <= offset {
                continue;
            }
            if position < offset || position + 3 > end {
                return Err("source projection cuts through a storage descriptor".into());
            }
            field.storage.insert(position - offset, owner.clone());
        }
        if let Ty::Storage { element } = ty {
            let owner = field
                .storage
                .remove(&0)
                .filter(|owner| owner.element == element)
                .ok_or("source typed storage field has no matching owner")?;
            Ok(Value::Storage(owner))
        } else if field.storage.is_empty() {
            Ok(Value::Words(field.words))
        } else if matches!(ty, Ty::Aggregate { .. }) {
            Ok(Value::PackedStorage(field))
        } else {
            Err("source storage field requires an owning type".into())
        }
    }
}

impl Value {
    fn scalar(value: u64) -> Self {
        Self::Words(vec![value])
    }

    fn words(self) -> Eval<Vec<u64>> {
        match self {
            Self::Words(words) => Ok(words),
            _ => Err("source value has no scalar or aggregate representation".into()),
        }
    }

    fn packed(self) -> Eval<Packed> {
        match self {
            Self::Words(words) => Ok(Packed::new(words)),
            Self::Storage(owner) => Ok(Packed::storage(owner)),
            Self::PackedStorage(value) => Ok(value),
            _ => Err("source value has no checked aggregate representation".into()),
        }
    }

    fn number(self) -> Eval<u64> {
        let words = self.words()?;
        if let [word] = words.as_slice() {
            Ok(*word)
        } else {
            Err("source value is not a scalar".into())
        }
    }

    fn sequence(self) -> Eval<Place> {
        match self {
            Self::Array(place) | Self::Slice(place) | Self::Region(Some(place)) => Ok(place),
            Self::Storage(storage) => storage.initialized(),
            Self::Region(None) => Ok(Place {
                owner: HEAP_OWNER,
                allocation: EMPTY_ALLOCATION,
                start: 0,
                allocation_width: 0,
                width: 0,
                mutable: true,
            }),
            _ => Err("source value is not a byte sequence".into()),
        }
    }
}

enum Stop {
    Return(Value),
    Trap,
    Reject(String),
}

impl From<&str> for Stop {
    fn from(error: &str) -> Self {
        Self::Reject(error.into())
    }
}

impl From<String> for Stop {
    fn from(error: String) -> Self {
        Self::Reject(error)
    }
}

type Eval<T> = Result<T, Stop>;

#[derive(Clone)]
enum Local {
    Value(Value),
    Record(Place),
}

struct Frame {
    serial: usize,
    locals: Vec<Option<Local>>,
    events: Vec<Event>,
}

impl Frame {
    fn local(&self, id: usize) -> Eval<&Local> {
        self.locals
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("unknown or uninitialized source local".into())
    }

    fn record(&self, id: usize) -> Eval<Place> {
        match self.local(id)? {
            Local::Record(place) | Local::Value(Value::Record(place)) => Ok(place.clone()),
            _ => Err("source record projection lacks a live record".into()),
        }
    }
}

struct Object {
    bytes: Vec<u8>,
    owner: usize,
    typed: bool,
}

struct Interpreter<'a> {
    program: &'a Program,
    objects: Vec<Option<Object>>,
    next_call: usize,
    budget: usize,
    mapping: Option<MappingPlan>,
    requests: usize,
    mappings: usize,
    releases: usize,
}

pub(super) struct Execution {
    pub root: Call,
    pub requests: usize,
    pub mappings: usize,
    pub releases: usize,
}

pub(super) fn execute(program: &Program, mapping: Option<MappingPlan>) -> Check<Execution> {
    let mut source = Interpreter {
        program,
        objects: vec![],
        next_call: 0,
        budget: MAX_STEPS,
        mapping,
        requests: 0,
        mappings: 0,
        releases: 0,
    };
    match source.call(program.executable_entry()?, vec![], 0) {
        Ok((root, _)) => {
            if source
                .objects
                .iter()
                .flatten()
                .any(|object| object.owner == HEAP_OWNER)
            {
                return Err("approved heap execution leaves a live mapping".into());
            }
            Ok(Execution {
                root,
                requests: source.requests,
                mappings: source.mappings,
                releases: source.releases,
            })
        }
        Err(Stop::Reject(error)) => Err(error),
        Err(_) => Err("source entry stopped outside its call boundary".into()),
    }
}

impl Interpreter<'_> {
    fn step(&mut self) -> Eval<()> {
        self.budget = self
            .budget
            .checked_sub(1)
            .ok_or("source execution budget exhausted")?;
        Ok(())
    }

    fn allocate(&mut self, owner: usize, bytes: Vec<u8>) -> Eval<Place> {
        if bytes.len() > MAX_ALLOCATION_BYTES {
            return Err("source allocation exceeds the native memory checker capacity".into());
        }
        let place = Place {
            owner,
            allocation: self.objects.len(),
            start: 0,
            allocation_width: bytes.len(),
            width: bytes.len(),
            mutable: true,
        };
        self.objects.push(Some(Object {
            owner,
            bytes,
            typed: false,
        }));
        Ok(place)
    }

    fn bytes(&self, place: &Place) -> Eval<&[u8]> {
        if place.allocation == EMPTY_ALLOCATION && place.width == 0 {
            return Ok(&[]);
        }
        self.objects
            .get(place.allocation)
            .and_then(Option::as_ref)
            .filter(|object| object.owner == place.owner)
            .and_then(|object| object.bytes.get(place.start..place.start + place.width))
            .ok_or("source access is outside its live object".into())
    }

    fn write(&mut self, place: &Place, value: &[u8]) -> Eval<()> {
        if !place.mutable || value.len() != place.width {
            return Err("source write exceeds its mutable borrow".into());
        }
        let target = self
            .objects
            .get_mut(place.allocation)
            .and_then(Option::as_mut)
            .filter(|object| object.owner == place.owner)
            .and_then(|object| object.bytes.get_mut(place.start..place.start + place.width))
            .ok_or("source write is outside its live object")?;
        target.copy_from_slice(value);
        Ok(())
    }

    fn call(&mut self, id: usize, values: Vec<Value>, depth: usize) -> Eval<(Call, Option<Value>)> {
        self.step()?;
        if depth >= MAX_DEPTH {
            return Err("source call depth exceeds the native checker capacity".into());
        }
        let function = self
            .program
            .functions
            .get(id)
            .ok_or("unknown approved function")?;
        // Closed image verification is an explicit bounded proof request.
        // Check tree shape on a heap worklist before recursive interpretation;
        // this policy does not constrain ordinary checking or native builds.
        crate::proof_budget::function_depth(&function.body)?;
        if (function.host_io && self.mapping.is_none()) || values.len() != function.parameters {
            return Err("closed native verification requires a matching import-free call".into());
        }
        let serial = self.next_call;
        self.next_call += 1;
        let mut frame = Frame {
            serial,
            locals: vec![None; function.locals.len()],
            events: vec![],
        };
        let mut arguments = Vec::new();
        for (index, (value, &ty)) in values.into_iter().zip(&function.locals).enumerate() {
            let argument = match (&value, ty) {
                (Value::Slice(place), Ty::Slice { mutable, .. })
                | (Value::Record(place), Ty::RecordRef { mutable, .. }) => {
                    if place.mutable != mutable {
                        return Err("source borrow mutability differs from its parameter".into());
                    }
                    for argument in &arguments {
                        if let Argument::Borrow(existing) = argument
                            && place.allocation == existing.place.allocation
                            && (mutable || existing.place.mutable)
                            && overlap(
                                place.start,
                                place.width,
                                existing.place.start,
                                existing.place.width,
                            )
                        {
                            return Err("source call contains conflicting borrows".into());
                        }
                    }
                    Argument::Borrow(Borrow {
                        place: place.clone(),
                        before: self.bytes(place)?.to_vec(),
                        after: vec![],
                    })
                }
                (Value::Region(place), Ty::ByteRegion) => Argument::Region(self.region(place)?),
                _ if self.has_storage_layout(ty) => {
                    Argument::Storage(self.storage_words(value.clone(), ty)?)
                }
                (Value::Words(words), _) if ty != Ty::ByteRegion && words.len() == ty.words() => {
                    Argument::Words(words.clone())
                }
                _ => return Err("source argument is outside the checked C1 ABI".into()),
            };
            arguments.push(argument);
            self.set_local(&mut frame, index, ty, value)?;
        }
        let value = match self.block(&function.body, &mut frame, &function.locals, depth) {
            Ok(value) | Err(Stop::Return(value)) => Some(value),
            Err(Stop::Trap) => None,
            Err(error) => return Err(error),
        };
        let result = match &value {
            Some(Value::Region(place)) if function.result == Ty::ByteRegion => {
                Some(Outcome::Region(self.region(place)?))
            }
            Some(value) if self.has_storage_layout(function.result) => Some(Outcome::Storage(
                self.storage_words(value.clone(), function.result)?,
            )),
            Some(Value::Words(words)) if words.len() == function.result.words() => {
                Some(Outcome::Words(words.clone()))
            }
            Some(_) => return Err("source return layout differs from its signature".into()),
            None => None,
        };
        for argument in &mut arguments {
            if let Argument::Borrow(borrow) = argument {
                borrow.after = self.bytes(&borrow.place)?.to_vec();
                if !borrow.place.mutable && borrow.before != borrow.after {
                    return Err("source call modified a shared borrow".into());
                }
            }
        }
        for object in &mut self.objects {
            if object.as_ref().is_some_and(|object| object.owner == serial) {
                *object = None;
            }
        }
        let call = Call {
            serial,
            function: id,
            args: arguments,
            events: frame.events,
            result,
        };
        Ok((call, value))
    }

    fn has_storage_layout(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Storage { .. })
            || matches!(ty, Ty::Aggregate { id, .. } if self.program.owned_aggregates.contains_key(&id))
    }

    fn storage_words(&self, value: Value, ty: Ty) -> Eval<Vec<StorageWord>> {
        let Packed { words, mut storage } = value.packed()?;
        if words.len() != ty.words() {
            return Err("source owned value width differs from its signature".into());
        }
        let mut result: Vec<_> = words.iter().copied().map(StorageWord::Scalar).collect();
        let mut pending = vec![(0, ty)];
        while let Some((at, ty)) = pending.pop() {
            match ty {
                Ty::Storage { element } => {
                    let owner = storage
                        .remove(&at)
                        .filter(|owner| owner.element == element && owner.length <= owner.capacity)
                        .ok_or("source storage descriptor differs from its owning field")?;
                    let width = owner
                        .capacity
                        .checked_mul(element_stride(element)?)
                        .ok_or("source storage descriptor extent overflows")?;
                    let region = self.region(&owner.place)?;
                    if region.bytes.len() != width
                        || words.get(at..at + 3)
                            != Some(&[0, owner.length as u64, owner.capacity as u64])
                    {
                        return Err(
                            "source storage descriptor has a different allocation extent".into(),
                        );
                    }
                    result[at] = StorageWord::Pointer(region);
                }
                Ty::Aggregate { id, .. } => {
                    if let Some(layout) = self.program.owned_aggregates.get(&id) {
                        let fields = match &layout.fields {
                            OwnedFields::Record(fields) => fields,
                            OwnedFields::Tagged(arms) => {
                                let tag = usize::try_from(words[at])
                                    .map_err(|_| "source result tag overflows")?;
                                arms.get(tag)
                                    .ok_or("source storage result has no active arm")?
                            }
                        };
                        pending.extend(fields.iter().map(|(offset, field)| (at + offset, *field)));
                    } else if self.program.opaque_types.contains_key(&id) {
                        return Err(
                            "opaque owning fields are outside closed heap verification".into()
                        );
                    }
                }
                Ty::ByteRegion | Ty::ChannelEndpoint { .. } => {
                    return Err("nested owner is outside typed storage ABI verification".into());
                }
                _ => {}
            }
        }
        if !storage.is_empty() {
            return Err("source value contains storage outside its active typed fields".into());
        }
        Ok(result)
    }

    fn region(&self, place: &Option<Place>) -> Eval<Region> {
        let bytes = match place {
            Some(place) => self.bytes(place)?.to_vec(),
            None => vec![],
        };
        Ok(Region {
            place: place.clone(),
            bytes,
        })
    }

    fn host(&mut self, import: Import, value: Value, frame: &mut Frame) -> Eval<Value> {
        let mapping = self
            .mapping
            .ok_or("closed source execution has no heap model")?;
        match import {
            Import::MemoryMap => Ok(Value::Region(self.map(
                value.number()?,
                mapping,
                false,
                frame,
            )?)),
            Import::MemoryUnmap => {
                let Value::Region(place) = value else {
                    return Err("source release requires a byte region owner".into());
                };
                if let Some(allocation) = &place {
                    frame
                        .events
                        .push(Event::Host(HostEvent::Unmap(self.region(&place)?)));
                    self.objects[allocation.allocation] = None;
                    self.releases += 1;
                }
                Ok(Value::Words(vec![]))
            }
            _ => Err("source host operation is outside closed heap verification".into()),
        }
    }

    fn map(
        &mut self,
        size: u64,
        mapping: MappingPlan,
        typed: bool,
        frame: &mut Frame,
    ) -> Eval<Option<Place>> {
        if size == 0 || size > i64::MAX as u64 {
            return Ok(None);
        }
        if size > MAX_ALLOCATION_BYTES as u64 || self.requests >= MAX_HEAP_REQUESTS {
            return Err("source mapping exceeds the closed heap check bounds".into());
        }
        self.requests += 1;
        let place = if matches!(mapping, MappingPlan::FailRequest(request) if request == self.requests)
        {
            None
        } else {
            self.mappings += 1;
            let live = self.allocate(HEAP_OWNER, vec![0; size as usize])?;
            self.objects[live.allocation]
                .as_mut()
                .ok_or("new mapping has no source object")?
                .typed = typed;
            Some(live)
        };
        frame.events.push(Event::Host(HostEvent::Map {
            size,
            result: self.region(&place)?,
            typed,
        }));
        Ok(place)
    }

    fn allocate_storage(
        &mut self,
        frame: &mut Frame,
        element: Element,
        capacity: u64,
    ) -> Eval<Value> {
        let stride = element_stride(element)? as u64;
        let Some(bytes) = capacity
            .checked_mul(stride)
            .filter(|&bytes| bytes <= i64::MAX as u64)
        else {
            return Ok(Value::Words(vec![
                1,
                AllocationError::SizeOverflow as u64,
                0,
                0,
            ]));
        };
        let mapping = self
            .mapping
            .ok_or("closed source execution has no typed heap model")?;
        let place = self.map(bytes, mapping, true, frame)?;
        if capacity != 0 && place.is_none() {
            return Ok(Value::Words(vec![
                1,
                AllocationError::OutOfMemory as u64,
                0,
                0,
            ]));
        }
        let capacity =
            usize::try_from(capacity).map_err(|_| "source storage capacity is too large")?;
        Ok(Value::PackedStorage(Packed::tagged_storage(
            0,
            TypedStorage {
                place,
                length: 0,
                capacity,
                element,
            },
        )))
    }

    fn storage<'frame>(&self, frame: &'frame Frame, local: usize) -> Eval<&'frame TypedStorage> {
        match frame.local(local)? {
            Local::Value(Value::Storage(storage)) => Ok(storage),
            _ => Err("source local has no live typed storage owner".into()),
        }
    }

    fn initialize_storage(
        &mut self,
        frame: &mut Frame,
        local: usize,
        element: Element,
        value: Value,
        return_on_full: bool,
    ) -> Eval<Value> {
        let mut storage = self.storage(frame, local)?.clone();
        if element != storage.element {
            return Err("source initialized element differs from the storage layout".into());
        }
        if storage.length == storage.capacity {
            if !return_on_full {
                return Ok(Value::scalar(0));
            }
            let mut words = vec![1];
            words.extend(value.words()?);
            return Ok(Value::Words(words));
        }
        let allocation = storage
            .place
            .clone()
            .ok_or("source spare space lacks a mapped allocation")?;
        let slot = element_place(allocation, storage.length as u64, element)?;
        self.write_element(frame, &slot, element, value)?;
        storage.length += 1;
        self.set_local(
            frame,
            local,
            Ty::Storage { element },
            Value::Storage(storage),
        )?;
        if return_on_full {
            Ok(Value::Words(vec![0; element.ty().words() + 1]))
        } else {
            Ok(Value::scalar(1))
        }
    }

    fn pop_storage(&mut self, frame: &mut Frame, local: usize, element: Element) -> Eval<Value> {
        let mut storage = self.storage(frame, local)?.clone();
        if element != storage.element {
            return Err("source popped element differs from the storage layout".into());
        }
        if storage.length == 0 {
            return Ok(Value::Words(vec![0; element.ty().words() + 1]));
        }
        let slot = element_place(storage.initialized()?, (storage.length - 1) as u64, element)?;
        let mut words = vec![1];
        words.extend(self.read_element(frame, &slot, element)?.words()?);
        storage.length -= 1;
        self.set_local(
            frame,
            local,
            Ty::Storage { element },
            Value::Storage(storage),
        )?;
        Ok(Value::Words(words))
    }

    fn transfer_storage(
        &mut self,
        frame: &mut Frame,
        source: usize,
        destination: usize,
        element: Element,
    ) -> Eval<Value> {
        let mut input = self.storage(frame, source)?.clone();
        let mut output = self.storage(frame, destination)?.clone();
        if source == destination || input.element != element || output.element != element {
            return Err("source storage transfer differs from its typed operands".into());
        }
        let stride = element_stride(element)?;
        if input.length > input.capacity {
            return Err("source transfer input length exceeds its capacity".into());
        }
        if let (Some(input), Some(output)) = (&input.place, &output.place)
            && input.allocation == output.allocation
        {
            return Err("source storage transfer aliases its destination".into());
        }
        let spare = output
            .capacity
            .checked_sub(output.length)
            .ok_or("source transfer destination length exceeds its capacity")?;
        if input.length > spare {
            return Ok(Value::scalar(0));
        }
        if input.length == 0 {
            return Ok(Value::scalar(1));
        }
        let initialized = input.initialized()?;
        let target = output
            .place
            .clone()
            .ok_or("source transfer destination has no mapping")?;
        // Each lane is read from the initialized prefix and immediately
        // written into spare destination space by the private ABI lowering.
        let lane = stride.min(8);
        for offset in (0..initialized.width).step_by(lane) {
            self.step()?;
            let from = Place {
                start: initialized.start + offset,
                width: lane,
                ..initialized.clone()
            };
            let to = Place {
                start: target.start + output.length * stride + offset,
                width: lane,
                ..target.clone()
            };
            let bytes = self.bytes(&from)?.to_vec();
            self.element_event(frame, &from, &bytes, false);
            self.write(&to, &bytes)?;
            self.element_event(frame, &to, &bytes, true);
        }
        output.length += input.length;
        input.length = 0;
        self.set_local(
            frame,
            source,
            Ty::Storage { element },
            Value::Storage(input),
        )?;
        self.set_local(
            frame,
            destination,
            Ty::Storage { element },
            Value::Storage(output),
        )?;
        Ok(Value::scalar(1))
    }

    fn element_event(&self, frame: &mut Frame, place: &Place, bytes: &[u8], write: bool) {
        if self
            .objects
            .get(place.allocation)
            .and_then(Option::as_ref)
            .is_some_and(|object| object.typed)
        {
            frame.events.push(Event::Access(HeapAccess {
                allocation: place.allocation,
                offset: place.start,
                bytes: bytes.to_vec(),
                write,
            }));
        }
    }

    fn write_element(
        &mut self,
        frame: &mut Frame,
        place: &Place,
        element: Element,
        value: Value,
    ) -> Eval<()> {
        let bytes = match element {
            Element::Record { .. } => value
                .words()?
                .into_iter()
                .flat_map(u64::to_le_bytes)
                .collect(),
            _ => value.number()?.to_le_bytes()[..element_stride(element)?].to_vec(),
        };
        self.write(place, &bytes)?;
        self.element_event(frame, place, &bytes, true);
        Ok(())
    }

    fn read_element(&self, frame: &mut Frame, place: &Place, element: Element) -> Eval<Value> {
        let bytes = self.bytes(place)?;
        self.element_event(frame, place, bytes, false);
        if matches!(element, Element::Record { .. }) {
            let words = bytes
                .as_chunks::<8>()
                .0
                .iter()
                .copied()
                .map(u64::from_le_bytes)
                .collect();
            Ok(Value::Words(words))
        } else {
            let mut word = [0; 8];
            word[..bytes.len()].copy_from_slice(bytes);
            Ok(Value::scalar(u64::from_le_bytes(word)))
        }
    }

    fn set_local(&mut self, frame: &mut Frame, local: usize, ty: Ty, value: Value) -> Eval<()> {
        let slot = frame.locals.get_mut(local).ok_or("unknown source local")?;
        let stored = match ty {
            Ty::Aggregate { .. } if !self.has_storage_layout(ty) => {
                let bytes = layout_bytes(&value.words()?);
                if let Some(Local::Record(place)) = slot {
                    self.write(place, &bytes)?;
                    Local::Record(place.clone())
                } else {
                    Local::Record(self.allocate(frame.serial, bytes)?)
                }
            }
            _ => Local::Value(value),
        };
        *slot = Some(stored);
        Ok(())
    }

    fn block(
        &mut self,
        block: &Block,
        frame: &mut Frame,
        types: &[Ty],
        depth: usize,
    ) -> Eval<Value> {
        for statement in &block.statements {
            self.step()?;
            match statement {
                Stmt::Set(id, expr) => {
                    let value = self.expr(expr, frame, types, depth)?;
                    self.set_local(frame, *id, types[*id], value)?;
                }
                Stmt::SetField {
                    local,
                    offset,
                    value,
                }
                | Stmt::SetBorrowedField {
                    local,
                    offset,
                    value,
                } => {
                    let record = frame.record(*local)?;
                    let bytes = self.field_bytes(value, frame, types, depth)?;
                    self.write(&word_place(record, *offset, bytes.len())?, &bytes)?;
                }
                Stmt::Store { base, index, value } => {
                    let element = sequence_element(base.ty)?;
                    let base = self.expr(base, frame, types, depth)?.sequence()?;
                    let index = self.expr(index, frame, types, depth)?.number()?;
                    let place = element_place(base, index, element)?;
                    let value = self.expr(value, frame, types, depth)?;
                    self.write_element(frame, &place, element, value)?;
                }
                Stmt::Return(expr) => {
                    return Err(Stop::Return(self.expr(expr, frame, types, depth)?));
                }
                Stmt::Eval(expr) => {
                    self.expr(expr, frame, types, depth)?;
                }
                Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_) => {}
                Stmt::While {
                    condition, body, ..
                } => {
                    while self.expr(condition, frame, types, depth)?.number()? != 0 {
                        self.block(body, frame, types, depth)?;
                    }
                }
            }
        }
        match &block.tail {
            Some(tail) => self.expr(tail, frame, types, depth),
            None => Ok(Value::Words(vec![])),
        }
    }

    fn expr(&mut self, expr: &Expr, frame: &mut Frame, types: &[Ty], depth: usize) -> Eval<Value> {
        self.step()?;
        match &expr.kind {
            ExprKind::Unit => Ok(Value::Words(vec![])),
            ExprKind::Number(value) => Ok(Value::scalar(*value)),
            ExprKind::Local(id) | ExprKind::MoveLocal(id) => {
                let moving = matches!(&expr.kind, ExprKind::MoveLocal(_));
                let value = match frame.local(*id)? {
                    Local::Value(value) => value.clone(),
                    Local::Record(place) => Value::Words(layout_words(self.bytes(place)?)?),
                };
                if moving {
                    frame.locals[*id] = None;
                }
                Ok(value)
            }
            ExprKind::MoveField { local, offset } => {
                let Some(Local::Value(Value::PackedStorage(record))) =
                    frame.locals.get_mut(*local).and_then(Option::as_mut)
                else {
                    return Err("source owning field lacks a live storage aggregate".into());
                };
                let field = record.project(*offset, expr.ty)?;
                let extent = *offset..*offset + expr.ty.words();
                record
                    .storage
                    .retain(|position, _| !extent.contains(position));
                Ok(field)
            }
            ExprKind::Consume(id) => {
                frame.local(*id)?;
                frame.locals[*id] = None;
                Ok(Value::Words(vec![]))
            }
            ExprKind::Array(elements) => {
                let (stride, len) = scalar_array_layout(expr.ty)?;
                if elements.len() != len {
                    return Err("source array elements differ from the declared length".into());
                }
                let mut bytes = Vec::with_capacity(stride * len);
                for element in elements {
                    let word = self.expr(element, frame, types, depth)?.number()?;
                    bytes.extend_from_slice(&scalar_array_word(word, stride)?[..stride]);
                }
                Ok(Value::Array(self.allocate(frame.serial, bytes)?))
            }
            ExprKind::RepeatArray(element) => {
                let (stride, len) = scalar_array_layout(expr.ty)?;
                let word = self.expr(element, frame, types, depth)?.number()?;
                let word = scalar_array_word(word, stride)?;
                Ok(Value::Array(
                    self.allocate(frame.serial, word[..stride].repeat(len))?,
                ))
            }
            ExprKind::Borrow(base) => {
                let place = self.expr(base, frame, types, depth)?.sequence()?;
                let mutable = expr.ty.borrow_mutability() == Some(true);
                if mutable && !place.mutable {
                    return Err("source slice borrow exceeds its parent permission".into());
                }
                Ok(Value::Slice(Place { mutable, ..place }))
            }
            ExprKind::BorrowRecord { local, offset } => {
                let Ty::RecordRef { words, mutable, .. } = expr.ty else {
                    return Err("source record borrow lacks a reference type".into());
                };
                let place = word_place(frame.record(*local)?, *offset, usize::from(words) * 8)?;
                if mutable && !place.mutable {
                    return Err("source reborrow exceeds its parent permission".into());
                }
                Ok(Value::Record(Place { mutable, ..place }))
            }
            ExprKind::ReadBorrowedField { local, offset } => {
                if let Local::Value(Value::PackedStorage(record)) = frame.local(*local)? {
                    let field = record.project(*offset, expr.ty)?;
                    return Ok(Value::Words(field.words()?));
                }
                let place = word_place(frame.record(*local)?, *offset, expr.ty.words() * 8)?;
                Ok(Value::Words(layout_words(self.bytes(&place)?)?))
            }
            ExprKind::RecordArray { local, offset, len } => {
                let Ty::Slice {
                    element: Element::Unsigned(8),
                    mutable,
                } = expr.ty
                else {
                    return Err("source record view must contain bytes".into());
                };
                let place = word_place(frame.record(*local)?, *offset, len.next_multiple_of(8))?;
                if mutable && !place.mutable {
                    return Err("source record view exceeds its parent permission".into());
                }
                Ok(Value::Slice(Place {
                    width: *len,
                    mutable,
                    ..place
                }))
            }
            ExprKind::Len(base) => {
                let stride = element_stride(sequence_element(base.ty)?)?;
                let base = self.expr(base, frame, types, depth)?.sequence()?;
                Ok(Value::scalar((base.width / stride) as u64))
            }
            ExprKind::Index { base, index, .. } => {
                let element = sequence_element(base.ty)?;
                let base = self.expr(base, frame, types, depth)?.sequence()?;
                let index = self.expr(index, frame, types, depth)?.number()?;
                let place = element_place(base, index, element)?;
                self.read_element(frame, &place, element)
            }
            ExprKind::Subslice { base, start, end } => {
                let stride = element_stride(sequence_element(base.ty)?)?;
                let base = self.expr(base, frame, types, depth)?.sequence()?;
                let start = self.expr(start, frame, types, depth)?.number()?;
                let end = self.expr(end, frame, types, depth)?.number()?;
                if start > end || end > (base.width / stride) as u64 {
                    return Err(Stop::Trap);
                }
                let mutable = expr.ty.borrow_mutability() == Some(true);
                if mutable && !base.mutable {
                    return Err("source subslice exceeds its parent permission".into());
                }
                Ok(Value::Slice(Place {
                    start: base.start + start as usize * stride,
                    width: (end - start) as usize * stride,
                    mutable,
                    ..base
                }))
            }
            ExprKind::AllocateStorage {
                element, capacity, ..
            } => {
                let capacity = self.expr(capacity, frame, types, depth)?.number()?;
                self.allocate_storage(frame, *element, capacity)
            }
            ExprKind::StorageExtent { local, capacity } => {
                let storage = self.storage(frame, *local)?;
                Ok(Value::scalar(
                    (if *capacity {
                        storage.capacity
                    } else {
                        storage.length
                    }) as u64,
                ))
            }
            ExprKind::InitializeStorage {
                local,
                element,
                value,
                return_on_full,
            } => {
                let value = self.expr(value, frame, types, depth)?;
                self.initialize_storage(frame, *local, *element, value, *return_on_full)
            }
            ExprKind::PopStorage { local, element } => self.pop_storage(frame, *local, *element),
            ExprKind::TransferStorage {
                source,
                destination,
                element,
            } => self.transfer_storage(frame, *source, *destination, *element),
            ExprKind::ReleaseStorage {
                owner,
                return_on_nonempty,
            } => {
                let Value::Storage(storage) = self.expr(owner, frame, types, depth)? else {
                    return Err("source release requires a typed storage owner".into());
                };
                if *return_on_nonempty && storage.length != 0 {
                    return Ok(Value::PackedStorage(Packed::tagged_storage(1, storage)));
                }
                self.host(Import::MemoryUnmap, Value::Region(storage.place), frame)?;
                Ok(Value::Words(vec![0; expr.ty.words()]))
            }
            ExprKind::Binary {
                op, left, right, ..
            } => {
                if matches!(left.ty, Ty::Signed(_))
                    && !matches!(op, Binary::Equal | Binary::NotEqual)
                {
                    return Err("signed arithmetic is outside closed heap verification".into());
                }
                let left = self.expr(left, frame, types, depth)?.number()?;
                if (*op == Binary::And && left == 0) || (*op == Binary::Or && left != 0) {
                    return Ok(Value::scalar(left));
                }
                let right = self.expr(right, frame, types, depth)?.number()?;
                binary(*op, left, right, expr.ty)
            }
            ExprKind::WrappingInteger {
                op: op @ (Binary::Add | Binary::Subtract | Binary::Multiply),
                left,
                right,
            } => {
                let Ty::Unsigned(bits @ (8 | 16 | 32 | 64)) = expr.ty else {
                    return Err("source wrapping arithmetic requires an unsigned integer".into());
                };
                let left = self.expr(left, frame, types, depth)?.number()?;
                let right = self.expr(right, frame, types, depth)?.number()?;
                let value = match op {
                    Binary::Add => left.wrapping_add(right),
                    Binary::Subtract => left.wrapping_sub(right),
                    Binary::Multiply => left.wrapping_mul(right),
                    _ => unreachable!("wrapping operator matched above"),
                };
                Ok(Value::scalar(value & (u64::MAX >> (64 - bits))))
            }
            ExprKind::Cast { value, .. } => {
                if matches!(value.ty, Ty::Signed(_)) {
                    return Err("signed conversion is outside closed heap verification".into());
                }
                let value = self.expr(value, frame, types, depth)?.number()?;
                fit(value, expr.ty)
            }
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } => {
                if self.expr(condition, frame, types, depth)?.number()? != 0 {
                    self.block(then_body, frame, types, depth)
                } else if let Some(otherwise) = else_body {
                    self.block(otherwise, frame, types, depth)
                } else {
                    Ok(Value::Words(vec![]))
                }
            }
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } => {
                let function = self
                    .program
                    .functions
                    .get(*id)
                    .ok_or("unknown source call")?;
                let mut values = Vec::new();
                for (argument, &ty) in args.iter().zip(&function.locals) {
                    let evaluated = self.expr(argument, frame, types, depth)?;
                    let evaluated = match (evaluated, ty) {
                        (Value::Array(place) | Value::Slice(place), Ty::Slice { mutable, .. }) => {
                            if mutable && !place.mutable {
                                return Err(
                                    "source slice call exceeds its parent permission".into()
                                );
                            }
                            Value::Slice(Place { mutable, ..place })
                        }
                        (other, _) => other,
                    };
                    values.push(evaluated);
                }
                let (call, result) = self.call(*id, values, depth + 1)?;
                frame.events.push(Event::Call(Box::new(call)));
                result.ok_or(Stop::Trap)
            }
            ExprKind::Call {
                callee: Callee::External(import),
                args,
            } => {
                let [argument] = args.as_slice() else {
                    return Err("source host call is outside the checked heap ABI".into());
                };
                let value = self.expr(argument, frame, types, depth)?;
                self.host(*import, value, frame)
            }
            ExprKind::MatchResult {
                value,
                success,
                success_body,
                error_body,
            } => {
                let words = self.expr(value, frame, types, depth)?.words()?;
                match words.as_slice() {
                    [0, payload] => {
                        self.set_local(frame, *success, types[*success], Value::scalar(*payload))?;
                        self.block(success_body, frame, types, depth)
                    }
                    [1, _] => self.block(error_body, frame, types, depth),
                    _ => Err("source result has an invalid tag or width".into()),
                }
            }
            ExprKind::MatchTag { value, arms } => {
                let value = self.expr(value, frame, types, depth)?.packed()?;
                let tag = value
                    .words
                    .first()
                    .ok_or("source match requires a tagged value")?;
                let arm = arms
                    .iter()
                    .find(|arm| &arm.tag == tag)
                    .ok_or("source match has no active arm")?;
                for &(local, offset) in &arm.bindings {
                    let ty = types[local];
                    self.set_local(frame, local, ty, value.project(offset, ty)?)?;
                }
                self.block(&arm.body, frame, types, depth)
            }
            ExprKind::Pack { tag, fields } => {
                let mut value = Packed::new(vec![0; expr.ty.words()]);
                if let Some(tag) = tag {
                    *value
                        .words
                        .first_mut()
                        .ok_or("tag has no word in the source layout")? = *tag;
                }
                for (offset, field) in fields {
                    let field = self.field_words(field, frame, types, depth)?;
                    let words = value
                        .words
                        .get_mut(*offset..offset + field.words.len())
                        .ok_or("source field exceeds its aggregate layout")?;
                    words.copy_from_slice(&field.words);
                    value.storage.extend(
                        field
                            .storage
                            .into_iter()
                            .map(|(at, owner)| (offset + at, owner)),
                    );
                }
                if value.storage.is_empty() {
                    Ok(Value::Words(value.words))
                } else {
                    Ok(Value::PackedStorage(value))
                }
            }
            ExprKind::Project { base, offset } => self
                .expr(base, frame, types, depth)?
                .packed()?
                .project(*offset, expr.ty),
            ExprKind::ResultSuccess(payload) => {
                let payload = self.expr(payload, frame, types, depth)?.number()?;
                Ok(Value::Words(vec![0, payload]))
            }
            ExprKind::ResultError => Ok(Value::Words(vec![1, 0])),
            _ => Err("source operation is outside closed native memory validation".into()),
        }
    }

    fn field_bytes(
        &mut self,
        field: &Expr,
        frame: &mut Frame,
        types: &[Ty],
        depth: usize,
    ) -> Eval<Vec<u8>> {
        let field = self.field_words(field, frame, types, depth)?;
        if !field.storage.is_empty() {
            return Err("source byte layout would erase a storage descriptor".into());
        }
        Ok(layout_bytes(&field.words))
    }

    fn field_words(
        &mut self,
        field: &Expr,
        frame: &mut Frame,
        types: &[Ty],
        depth: usize,
    ) -> Eval<Packed> {
        let value = self.expr(field, frame, types, depth)?;
        if let Ty::Array {
            element: Element::Unsigned(8),
            len,
        } = field.ty
        {
            let mut bytes = self.bytes(&value.sequence()?)?.to_vec();
            bytes.resize(len.next_multiple_of(8), 0);
            Ok(Packed::new(layout_words(&bytes)?))
        } else {
            value.packed()
        }
    }
}

fn scalar_array_layout(ty: Ty) -> Eval<(usize, usize)> {
    let Ty::Array {
        element: element @ (Element::Unsigned(_) | Element::Signed(_)),
        len,
    } = ty
    else {
        return Err("closed native array construction requires integer elements".into());
    };
    let stride = element_stride(element)?;
    if len > MAX_ALLOCATION_BYTES / stride {
        return Err("source array exceeds the native memory checker capacity".into());
    }
    Ok((stride, len))
}

fn scalar_array_word(word: u64, stride: usize) -> Eval<[u8; 8]> {
    let bytes = word.to_le_bytes();
    if bytes[stride..].iter().any(|&byte| byte != 0) {
        return Err("source array element exceeds its integer width".into());
    }
    Ok(bytes)
}

fn overlap(a: usize, a_width: usize, b: usize, b_width: usize) -> bool {
    a_width != 0 && b_width != 0 && a < b + b_width && b < a + a_width
}

fn layout_bytes(words: &[u64]) -> Vec<u8> {
    words
        .iter()
        .rev()
        .flat_map(|word| word.to_le_bytes())
        .collect()
}

fn layout_words(bytes: &[u8]) -> Eval<Vec<u64>> {
    let (words, remainder) = bytes.as_chunks::<8>();
    if !remainder.is_empty() {
        return Err("source record storage is not word-aligned".into());
    }
    Ok(words
        .iter()
        .rev()
        .copied()
        .map(u64::from_le_bytes)
        .collect())
}

fn word_place(place: Place, word_offset: usize, width: usize) -> Eval<Place> {
    let end = place
        .width
        .checked_sub(8 * word_offset)
        .ok_or("source field offset exceeds its record")?;
    let start = end
        .checked_sub(width)
        .ok_or("source field width exceeds its record")?;
    Ok(Place {
        start: place.start + start,
        width,
        ..place
    })
}

fn sequence_element(ty: Ty) -> Eval<Element> {
    ty.sequence_element()
        .ok_or("source operation needs a typed sequence".into())
}

fn element_stride(element: Element) -> Eval<usize> {
    if element.owned() {
        return Err("owner elements are outside closed heap verification".into());
    }
    element
        .bytes()
        .ok_or("source element has no storage stride".into())
}

fn element_place(place: Place, index: u64, element: Element) -> Eval<Place> {
    let stride = element_stride(element)?;
    if index >= (place.width / stride) as u64 {
        return Err(Stop::Trap);
    }
    Ok(Place {
        start: place.start + index as usize * stride,
        width: stride,
        ..place
    })
}

fn fit(value: u64, ty: Ty) -> Eval<Value> {
    let width = super::super::super::bits(ty).ok_or("source arithmetic requires a scalar type")?;
    if width < 64 && value >= 1 << width {
        return Err(Stop::Trap);
    }
    Ok(Value::scalar(value))
}

fn binary(op: Binary, left: u64, right: u64, ty: Ty) -> Eval<Value> {
    if op.bitwise() {
        let Ty::Unsigned(bits) = ty else {
            return Err("source bit operation requires an unsigned integer".into());
        };
        return fit(op.bits(left, right, bits).ok_or(Stop::Trap)?, ty);
    }
    let result = match op {
        Binary::Add => left.checked_add(right),
        Binary::Subtract => left.checked_sub(right),
        Binary::Multiply => left.checked_mul(right),
        Binary::Divide => left.checked_div(right),
        Binary::Modulo => left.checked_rem(right),
        Binary::Equal => Some(u64::from(left == right)),
        Binary::NotEqual => Some(u64::from(left != right)),
        Binary::Less => Some(u64::from(left < right)),
        Binary::LessEqual => Some(u64::from(left <= right)),
        Binary::Greater => Some(u64::from(left > right)),
        Binary::GreaterEqual => Some(u64::from(left >= right)),
        Binary::And | Binary::Or => Some(right),
        _ => return Err("unsupported source arithmetic operation".into()),
    };
    fit(result.ok_or(Stop::Trap)?, ty)
}

#[cfg(test)]
mod depth_tests {
    use super::*;

    fn deep_casts() -> Expr {
        let mut value = Expr {
            ty: Ty::Unsigned(8),
            kind: ExprKind::Number(0),
            borrowed_argument: None,
            arithmetic_span: None,
            call_span: None,
            exit_span: None,
            erased_call: None,
        };
        for _ in 0..20_000 {
            value = Expr {
                ty: Ty::Unsigned(8),
                kind: ExprKind::Cast {
                    value: Box::new(value),
                    checked: false,
                },
                borrowed_argument: None,
                arithmetic_span: None,
                call_span: None,
                exit_span: None,
                erased_call: None,
            };
        }
        value
    }

    #[test]
    fn closed_memory_proofs_preflight_root_and_callee_depth_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = crate::parser::parse_source(
                    "function helper() -> UInt8 { 0 }\n\
                     function main() -> UInt8 { helper() }",
                )
                .unwrap();
                let mut program = crate::elaborate::elaborate(&source, &[], false).unwrap();
                let helper = program
                    .functions
                    .iter()
                    .position(|f| f.name == "helper")
                    .unwrap();
                let shallow = execute(&program, None).unwrap();
                assert!(
                    matches!(shallow.root.result, Some(Outcome::Words(ref words)) if words == &[0])
                );

                program.functions[helper].body.tail = Some(Box::new(deep_casts()));
                assert_eq!(
                    execute(&program, None).err().unwrap(),
                    "proof resource budget exhausted (nesting depth)"
                );
                let entry = program.executable_entry().unwrap();
                program.functions[entry].body.tail = Some(Box::new(deep_casts()));
                assert_eq!(
                    execute(&program, None).err().unwrap(),
                    "proof resource budget exhausted (nesting depth)"
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
