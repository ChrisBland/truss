// Copyright Bret Taylor

//! Check typed-core data flow and machine value shapes independently of elaboration.

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

use crate::ir::{
    self, Binary, Block, Callee, ChannelEnd, ChannelOperation, CheckedOperation, Element, Expr,
    ExprKind, Function, OwnedFields, Program, ScopeCheck, Stmt, Ty, borrows,
};

mod walk;

type Check<T> = Result<T, String>;
type OwnershipMask = u16;

pub fn validate(program: &Program) -> Check<()> {
    if !program
        .resource_types
        .iter()
        .all(|id| program.opaque_types.contains_key(id))
    {
        return Err("core resource types must have opaque representations".into());
    }
    if program.task_results.keys().any(|id| {
        program.opaque_types.get(id) != Some(&usize::MAX) || !program.resource_types.contains(id)
    }) {
        return Err("core task types must be scheduler-owned resources".into());
    }
    if program.cancellation_token.is_some_and(|token| {
        !matches!(token, Ty::RecordRef { id, words: 1, mutable: false }
            if program.opaque_types.get(&id) == Some(&usize::MAX)
                && !program.resource_types.contains(&id))
    }) {
        return Err("invalid scoped cancellation token type".into());
    }
    if program.mutex_states.iter().any(|(id, state)| {
        program.opaque_types.get(id) != Some(&usize::MAX) || !program.resource_types.contains(id)
            || !matches!(state, Ty::Aggregate { id, words: 1..=7 }
                if !program.opaque_types.contains_key(id) && !program.owned_aggregates.contains_key(id))
    }) {
        return Err("core mutex types require a private handle and a copyable record".into());
    }
    if let Some(entry) = program.entry {
        let entry = program.functions.get(entry).ok_or("invalid entry point")?;
        if entry.parameters != 0
            || !matches!(entry.result, Ty::Unit | Ty::Unsigned(8))
            || !entry.proof.requires.is_empty()
        {
            return Err("entry point must have no parameters and return UInt8 or ()".into());
        }
    }
    let mut layouts = BTreeMap::new();
    let mut ownership = BTreeMap::new();
    for &id in program.owned_aggregates.keys() {
        resolve_ownership(program, id, &mut ownership, &mut BTreeSet::new())?;
    }
    for function in &program.functions {
        let mut checker = Validator {
            program,
            function,
            layouts: &mut layouts,
            ownership: &ownership,
            calls: BTreeSet::new(),
            captured_owners: BTreeSet::new(),
            active_views: Vec::new(),
            pending_resources: 0,
            needs_proof: false,
        };
        checker
            .function()
            .map_err(|error| format!("{}: {error}", function.name))?;
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Init {
    Never,
    Maybe,
    Always,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct LocalState {
    init: Init,
    // Every word in a move-only value, including copyable words in a moved field.
    available: OwnershipMask,
    may_own: OwnershipMask,
    borrowed_from: Option<usize>,
}

impl LocalState {
    const EMPTY: Self = Self {
        init: Init::Never,
        available: 0,
        may_own: 0,
        borrowed_from: None,
    };

    fn live(owners: OwnershipMask, width: usize) -> Self {
        Self {
            init: Init::Always,
            available: if owners != 0 { word_mask(0, width) } else { 0 },
            may_own: owners,
            borrowed_from: None,
        }
    }

    fn require_words(&self, words: OwnershipMask) -> Check<()> {
        if self.available & words != words {
            return Err("field may be uninitialized after a move".into());
        }
        Ok(())
    }

    fn move_words(&mut self, words: OwnershipMask) -> Check<()> {
        if self.available & words != words {
            return Err("owned field may have already moved".into());
        }
        self.available &= !words;
        self.may_own &= !words;
        Ok(())
    }
}

type State = Vec<LocalState>;
type Flow = Option<State>;

fn merge(a: Flow, b: Flow) -> Flow {
    match (a, b) {
        (Some(mut left), Some(right)) => {
            for (a, b) in left.iter_mut().zip(right) {
                if a.init != b.init {
                    a.init = Init::Maybe;
                }
                a.available &= b.available;
                a.may_own |= b.may_own;
                if a.borrowed_from != b.borrowed_from {
                    a.borrowed_from = None;
                }
            }
            Some(left)
        }
        (left, right) => left.or(right),
    }
}

struct CallSignature {
    parameters: Vec<Ty>,
    reads: Vec<usize>,
    writes: Vec<usize>,
    borrowed_result: Option<usize>,
}

struct Validator<'a> {
    program: &'a Program,
    function: &'a Function,
    layouts: &'a mut BTreeMap<usize, Aggregate>,
    ownership: &'a BTreeMap<usize, Ownership>,
    calls: BTreeSet<usize>,
    captured_owners: BTreeSet<usize>,
    active_views: Vec<(usize, Range<usize>)>,
    pending_resources: usize,
    needs_proof: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Record,
    Tagged,
}

struct Aggregate {
    words: u8,
    shape: Option<Shape>,
}

/// One bit per ownership-bearing field or tag. A tagged value is a single
/// unit until its active variant is opened by a consuming match.
#[derive(Clone, Copy, Default)]
struct Ownership {
    all: OwnershipMask,
    strict: OwnershipMask,
    storage: OwnershipMask,
}

fn word_mask(offset: usize, words: usize) -> OwnershipMask {
    ((1 << words) - 1) << offset
}

fn owner_at(program: &Program, ty: Ty) -> Ownership {
    let (owned, strict) = match ty {
        Ty::ByteRegion | Ty::Storage { .. } | Ty::ChannelEndpoint { .. } => (true, true),
        Ty::Aggregate { id, .. } => (
            program.opaque_types.contains_key(&id),
            program.resource_types.contains(&id),
        ),
        _ => (false, false),
    };
    if owned {
        Ownership {
            all: 1,
            strict: OwnershipMask::from(strict),
            storage: word_mask(0, ty.words()),
        }
    } else {
        Ownership::default()
    }
}

fn resolve_ownership(
    program: &Program,
    id: usize,
    cache: &mut BTreeMap<usize, Ownership>,
    pending: &mut BTreeSet<usize>,
) -> Check<Ownership> {
    let root = id;
    let mut work = vec![(id, false)];
    while let Some((id, finish)) = work.pop() {
        if cache.contains_key(&id) {
            continue;
        }
        let layout = program
            .owned_aggregates
            .get(&id)
            .ok_or("invalid owned aggregate layout")?;
        if !finish {
            if !pending.insert(id)
                || !(1..=ir::MAX_AGGREGATE_WORDS).contains(&layout.words)
                || (program.opaque_types.contains_key(&id) && !program.resource_types.contains(&id))
            {
                return Err("invalid owned aggregate layout".into());
            }
            work.push((id, true));
            let mut dependencies = Vec::new();
            let mut collect_dependencies = |fields: &[(usize, Ty)]| -> Check<()> {
                for &(_, field) in fields {
                    if let Ty::Aggregate { id, words } = field
                        && let Some(child) = program.owned_aggregates.get(&id)
                    {
                        if words != child.words {
                            return Err("owned aggregate field has an inconsistent type".into());
                        }
                        dependencies.push(id);
                    }
                }
                Ok(())
            };
            match &layout.fields {
                OwnedFields::Record(fields) => collect_dependencies(fields)?,
                OwnedFields::Tagged(tags) => {
                    for fields in tags {
                        collect_dependencies(fields)?;
                    }
                }
            }
            work.extend(dependencies.into_iter().rev().map(|id| (id, false)));
            continue;
        }
        let ty = Ty::Aggregate {
            id,
            words: layout.words,
        };
        let collect = |fields: &[(usize, Ty)], tagged: bool| -> Check<Ownership> {
            let mut masks = Ownership::default();
            let mut used = vec![false; ty.words()];
            used[0] = tagged;
            for &(offset, field) in fields {
                let width = record_field(ty, offset, field)?;
                mark(&mut used, offset, width)?;
                let mask = match field {
                    Ty::Aggregate { id, words } if program.owned_aggregates.contains_key(&id) => {
                        if words != program.owned_aggregates[&id].words {
                            return Err("owned aggregate field has an inconsistent type".into());
                        }
                        *cache
                            .get(&id)
                            .ok_or("unresolved owned aggregate dependency")?
                    }
                    field => owner_at(program, field),
                };
                let scoped_owner = matches!(field, Ty::Aggregate { id: child, .. }
                    if program.resource_types.contains(&child)
                        && program.opaque_types.get(&child).is_some_and(|scope|
                            *scope != usize::MAX && Some(scope) != program.opaque_types.get(&id)));
                if program.opaque_types.contains_key(&id)
                    && mask.all != 0
                    && !matches!(field, Ty::Storage { .. })
                    && !scoped_owner
                {
                    return Err("opaque resources can own only direct storage fields or a bound opaque resource".into());
                }
                if tagged {
                    masks.all |= OwnershipMask::from(mask.all != 0);
                    masks.strict |= OwnershipMask::from(mask.strict != 0);
                    if mask.all != 0 {
                        masks.storage = word_mask(0, ty.words());
                    }
                } else if width != 0 {
                    masks.all |= mask.all << offset;
                    masks.strict |= mask.strict << offset;
                    masks.storage |= mask.storage << offset;
                }
            }
            Ok(masks)
        };
        let own = match &layout.fields {
            OwnedFields::Record(fields) => collect(fields, false)?,
            OwnedFields::Tagged(tags) => {
                let mut masks = Ownership::default();
                for tag in tags {
                    let mask = collect(tag, true)?;
                    masks.all |= mask.all;
                    masks.strict |= mask.strict;
                    masks.storage |= mask.storage;
                }
                masks
            }
        };
        if program.opaque_types.contains_key(&id)
            && (!matches!(&layout.fields, OwnedFields::Record(_)) || own.strict == 0)
        {
            return Err("invalid opaque storage resource layout".into());
        }
        pending.remove(&id);
        if own.all == 0 {
            return Err("move-only aggregate layout has no owners".into());
        }
        cache.insert(id, own);
    }
    cache
        .get(&root)
        .copied()
        .ok_or_else(|| "unresolved owned aggregate layout".into())
}

impl Validator<'_> {
    fn function(&mut self) -> Check<()> {
        let signature = self
            .function
            .locals
            .get(..self.function.parameters)
            .ok_or("missing parameter locals")?;
        if self.function.representation_scope.is_some() && self.function.borrowed_result.is_some() {
            return Err("borrowed results require an application function".into());
        }
        validate_signature(
            signature,
            self.function.result,
            true,
            self.function.borrowed_result,
        )?;
        let mut reads = BTreeSet::new();
        for &parameter in &self.function.reads {
            if !reads.insert(parameter)
                || signature
                    .get(parameter)
                    .and_then(|ty| ty.borrow_mutability())
                    .is_none()
            {
                return Err("invalid declared core read effect".into());
            }
        }
        let mut writes = BTreeSet::new();
        for &parameter in &self.function.proof.writes {
            if !writes.insert(parameter)
                || signature
                    .get(parameter)
                    .and_then(|ty| ty.borrow_mutability())
                    != Some(true)
            {
                return Err("invalid declared core write effect".into());
            }
        }
        self.ty(self.function.result)?;
        for ty in &self.function.locals {
            self.ty(*ty)?;
        }
        let mut mutable = BTreeSet::new();
        for &id in &self.function.mutable_locals {
            let ty = self.local(id)?;
            if id < self.function.parameters
                || ty == Ty::Unit
                || ty.borrow_mutability().is_some()
                || !mutable.insert(id)
            {
                return Err(format!("invalid mutable local {id}"));
            }
        }
        let mut state = vec![LocalState::EMPTY; self.function.locals.len()];
        for (slot, ty) in state.iter_mut().zip(signature) {
            *slot = LocalState::live(self.owners(*ty).all, ty.words());
        }
        let proof = &self.function.proof;
        self.needs_proof = !proof.requires.is_empty() || proof.ensures.is_some();
        for (index, requirement) in proof.requires.iter().enumerate() {
            if index != 0 && matches!(requirement, crate::proof::Predicate::StableFile(_)) {
                return Err("stable_file must be the first standalone theorem requirement".into());
            }
            requirement.check_requirement_placement()?;
        }
        if proof.terminates && !proof.no_trap {
            return Err("termination must also establish absence of traps".into());
        }
        if let Some((result, guarantee)) = &proof.ensures {
            exact(self.local(*result)?, self.function.result)?;
            guarantee.check_range_placement(true)?;
            if *result < self.function.parameters || mutable.contains(result) {
                return Err("invalid postcondition result local".into());
            }
        }
        if let Some(state) = self.block(&self.function.body, state, self.function.result)? {
            self.check_resources_released(&state)?;
        }
        if self.needs_proof && !self.function.has_proof {
            return Err("function proof metadata omits obligations".into());
        }
        if !self.calls.iter().eq(&self.function.calls) {
            return Err("function call metadata differs from its executable body".into());
        }
        Ok(())
    }

    fn check_result_borrow(&self, value: &Expr, state: &State) -> Check<Option<usize>> {
        let Some(parameter) = self.function.borrowed_result else {
            return Ok(None);
        };
        let (local, _) = borrows::origin(value)
            .ok_or("returned view has no origin in the declared borrowed input")?;
        if local != parameter
            && state.get(local).and_then(|local| local.borrowed_from) != Some(parameter)
        {
            return Err("returned view must come from the declared borrowed input".into());
        }
        Ok(Some(parameter))
    }

    fn check_view_mutation(&self, local: usize, region: Range<usize>) -> Check<()> {
        if self.active_views.iter().any(|(origin, view)| {
            local == *origin && region.start.max(view.start) < region.end.min(view.end)
        }) {
            return Err("cannot mutate storage while a returned view is borrowed".into());
        }
        Ok(())
    }

    fn ty(&mut self, ty: Ty) -> Check<()> {
        match ty {
            Ty::Unsigned(bits) | Ty::Signed(bits) => validate_width(bits),
            Ty::Slice { element, .. } => self.sequence_layout(element),
            Ty::Array { element, len } => {
                self.sequence_layout(element)?;
                len.checked_mul(element.bytes().ok_or("invalid sequence element layout")?)
                    .ok_or("array layout overflows")?;
                Ok(())
            }
            Ty::Aggregate { id, words } => {
                if !(1..=ir::MAX_AGGREGATE_WORDS).contains(&words) {
                    return Err(format!("aggregate {id} has invalid word count {words}"));
                }
                if self
                    .program
                    .owned_aggregates
                    .get(&id)
                    .is_some_and(|layout| layout.words != words)
                {
                    return Err(format!("owned aggregate {id} has inconsistent layouts"));
                }
                let layout = self
                    .layouts
                    .entry(id)
                    .or_insert(Aggregate { words, shape: None });
                if layout.words != words {
                    return Err(format!("aggregate {id} has inconsistent layouts"));
                }
                Ok(())
            }
            Ty::RecordRef { id, words, .. } => {
                if self.ownership.contains_key(&id) && !self.program.resource_types.contains(&id) {
                    return Err("records containing owners cannot be borrowed yet".into());
                }
                self.aggregate_shape(Ty::Aggregate { id, words }, Shape::Record)
            }
            Ty::Storage { element } => self.storage_layout(element),
            Ty::ChannelEndpoint { element, .. } => {
                if element.ty().words() > 7 {
                    return Err("invalid channel payload width".into());
                }
                self.storage_layout(element)
            }
            Ty::Unit | Ty::Bool | Ty::ByteRegion | Ty::FrameResult(_) => Ok(()),
        }
    }

    fn storage_layout(&mut self, element: Element) -> Check<()> {
        match element {
            Element::OwnedRegion => Ok(()),
            Element::OwnedAggregate { words: 1..=7, .. }
                if self.strict_owner(element.ty()).is_some() =>
            {
                self.ty(element.ty())
            }
            _ => self.sequence_layout(element),
        }
    }

    fn sequence_layout(&mut self, element: Element) -> Check<()> {
        match element {
            Element::OwnedRegion | Element::OwnedAggregate { .. } => {
                Err("a core slice or array cannot contain owners".into())
            }
            Element::Unsigned(bits) | Element::Signed(bits) => validate_width(bits),
            Element::Record { id, .. } => {
                if self.program.opaque_types.contains_key(&id) || self.ownership.contains_key(&id) {
                    return Err("a core sequence cannot contain opaque owners".into());
                }
                self.aggregate_shape(element.ty(), Shape::Record)
            }
        }
    }

    fn aggregate_shape(&mut self, ty: Ty, expected: Shape) -> Check<()> {
        let Ty::Aggregate { id, .. } = ty else {
            return Err("operation requires a core aggregate".into());
        };
        self.ty(ty)?;
        let layout = self.layouts.get_mut(&id).unwrap();
        if let Some(previous) = layout.shape.replace(expected)
            && previous != expected
        {
            return Err(format!(
                "aggregate {id} has conflicting record and tag operations"
            ));
        }
        Ok(())
    }

    fn local(&self, id: usize) -> Check<Ty> {
        self.function
            .locals
            .get(id)
            .copied()
            .ok_or_else(|| format!("invalid local {id}"))
    }

    fn initialized(&self, id: usize, state: &State) -> Check<Ty> {
        let ty = self.local(id)?;
        if state[id].init != Init::Always {
            return Err(format!("local {id} may be uninitialized"));
        }
        Ok(ty)
    }

    fn check_owner_available_to_move(&self, local: usize) -> Check<()> {
        if self.captured_owners.contains(&local) {
            return Err(
                "cannot move or replace an owned value while its storage is captured".into(),
            );
        }
        Ok(())
    }

    fn check_resources_released(&self, state: &State) -> Check<()> {
        if self.pending_resources != 0 {
            return Err("return would discard a resource already passed as a call argument or packed as a field".into());
        }
        for (local, (ty, initialized)) in self.function.locals.iter().zip(state).enumerate() {
            if initialized.may_own & self.owners(*ty).strict != 0
                && let Some(owner) = self.strict_owner(*ty)
            {
                return Err(format!(
                    "{owner} in local {local} must be released or transferred before returning"
                ));
            }
        }
        Ok(())
    }

    fn bind(&self, local: usize, state: &mut State) -> Check<Ty> {
        let ty = self.local(local)?;
        if state[local].init != Init::Never || !owned_value(ty) {
            return Err(format!("invalid fresh pattern local {local}"));
        }
        state[local] = LocalState::live(self.owners(ty).all, ty.words());
        Ok(ty)
    }

    fn block(&mut self, block: &Block, state: State, result: Ty) -> Check<Flow> {
        self.walk(block, state, result)
    }

    fn leaf_expr(&mut self, expression: &Expr, mut state: State) -> Check<Flow> {
        let ty = expression.ty;
        match &expression.kind {
            ExprKind::Unit => exact(ty, Ty::Unit)?,
            ExprKind::Number(value) => {
                let valid = match ty {
                    Ty::Bool => *value <= 1,
                    ty => ty.decode_integer(*value).is_some(),
                };
                if !valid {
                    return Err("literal does not fit its core type".into());
                }
            }
            ExprKind::Local(id) => {
                exact(ty, self.initialized(*id, &state)?)?;
                if self.is_owned(ty) {
                    return Err("owned values must be moved".into());
                }
            }
            ExprKind::MoveLocal(id) => {
                exact(ty, self.initialized(*id, &state)?)?;
                if !self.is_owned(ty) {
                    return Err("move requires an owned value".into());
                }
                self.check_owner_available_to_move(*id)?;
                state[*id].move_words(word_mask(0, ty.words()))?;
                state[*id] = LocalState::EMPTY;
            }
            ExprKind::MoveField { local, offset } => {
                let record = self.initialized(*local, &state)?;
                if !self.is_owned(ty) || !self.declared_owned_field(record, *offset, ty) {
                    return Err("move requires a declared owned record field".into());
                }
                self.check_owner_available_to_move(*local)?;
                state[*local].move_words(word_mask(*offset, ty.words()))?;
            }
            ExprKind::Consume(id) => {
                exact(ty, Ty::Unit)?;
                let owner = self.initialized(*id, &state)?;
                if !self.is_resource(owner)
                    || matches!(owner, Ty::Aggregate { id, .. } if self.ownership.contains_key(&id))
                {
                    return Err("consume requires a nominal resource owner".into());
                }
                self.opaque_access(owner)?;
                self.check_owner_available_to_move(*id)?;
                state[*id] = LocalState::EMPTY;
            }
            ExprKind::BorrowRecord { local, offset } => {
                let pointee = ty
                    .record_pointee()
                    .ok_or("record borrow requires a reference type")?;
                let record =
                    self.record_storage(*local, &state, ty.borrow_mutability() == Some(true))?;
                let field = *offset != 0 || record != pointee;
                if field {
                    self.opaque_access(record)?;
                }
                if self.is_opaque(pointee) {
                    if field
                        && (!self.is_resource(pointee)
                            || !self.declared_owned_field(record, *offset, pointee))
                    {
                        return Err(
                            "a core opaque borrow requires declared resource storage".into()
                        );
                    }
                    if self.local(*local)?.record_pointee().is_none() {
                        state[*local].require_words(word_mask(*offset, pointee.words()))?;
                    }
                } else if matches!(record, Ty::Aggregate { id, .. } if self.ownership.contains_key(&id))
                {
                    self.copyable_record_field(*local, record, *offset, pointee, &state)?;
                } else {
                    project(record, *offset, pointee)?;
                }
            }
            ExprKind::ReadBorrowedField { local, offset } => {
                self.check_field_value(ty)?;
                let record = self.record_storage(*local, &state, false)?;
                self.opaque_access(record)?;
                if let Ty::Slice {
                    element,
                    mutable: false,
                } = ty
                {
                    if element.owned()
                        || !self.declared_owned_field(record, *offset, Ty::Storage { element })
                    {
                        return Err("borrow requires an initialized typed storage field".into());
                    }
                    if self.local(*local)?.record_pointee().is_none() {
                        state[*local].require_words(word_mask(*offset, 3))?;
                    }
                } else {
                    self.copyable_record_field(*local, record, *offset, ty, &state)?;
                }
            }
            ExprKind::RecordArray { local, offset, len } => {
                let Ty::Slice { element, mutable } = ty else {
                    return Err("inline array view requires a slice type".into());
                };
                let record = self.record_storage(*local, &state, mutable)?;
                self.opaque_access(record)?;
                self.copyable_record_field(
                    *local,
                    record,
                    *offset,
                    Ty::Array { element, len: *len },
                    &state,
                )?;
            }
            ExprKind::StorageExtent { local, .. } => {
                exact(ty, Ty::Unsigned(64))?;
                if !matches!(self.initialized(*local, &state)?, Ty::Storage { .. }) {
                    return Err("storage extent requires a live storage owner".into());
                }
            }
            ExprKind::PopStorage { local, element } => {
                self.tagged_result(ty, &[&[], &[(1, element.ty())]])?;
                self.mutable_storage(*local, *element, &state, "pop_initialized")?;
            }
            ExprKind::TransferStorage {
                source,
                destination,
                element,
            } => {
                exact(ty, Ty::Bool)?;
                if source == destination {
                    return Err("transfer_initialized requires distinct storage owners".into());
                }
                self.mutable_storage(*source, *element, &state, "transfer_initialized")?;
                self.mutable_storage(*destination, *element, &state, "transfer_initialized")?;
            }
            ExprKind::ResultError => frame_result(ty)?,
            _ => unreachable!("recursive core operation must use a continuation"),
        }
        Ok(Some(state))
    }

    fn mutable_storage(
        &self,
        local: usize,
        element: Element,
        state: &State,
        operation: &str,
    ) -> Check<()> {
        exact(self.initialized(local, state)?, Ty::Storage { element })?;
        if !self.function.mutable_locals.contains(&local) || self.captured_owners.contains(&local) {
            return Err(format!(
                "{operation} requires a mutable storage owner without a live borrow"
            ));
        }
        Ok(())
    }

    fn tagged_result(&mut self, ty: Ty, variants: &[&[(usize, Ty)]]) -> Check<()> {
        self.aggregate_shape(ty, Shape::Tagged)?;
        let Ty::Aggregate { id, .. } = ty else {
            unreachable!()
        };
        let words = variants
            .iter()
            .flat_map(|fields| fields.iter())
            .map(|(offset, ty)| offset + ty.words())
            .max()
            .unwrap_or(1);
        if ty.words() != words {
            return Err("intrinsic has an invalid result width".into());
        }
        if variants
            .iter()
            .flat_map(|fields| fields.iter())
            .any(|(_, ty)| self.is_owned(*ty))
        {
            let Some(layout) = self.program.owned_aggregates.get(&id) else {
                return Err("intrinsic requires a result retaining ownership".into());
            };
            if !matches!(&layout.fields, OwnedFields::Tagged(tags) if tags.iter().map(Vec::as_slice).eq(variants.iter().copied()))
            {
                return Err("intrinsic has an invalid owned result layout".into());
            }
        } else if self.is_owned(ty) {
            return Err("intrinsic cannot invent a result owner".into());
        }
        Ok(())
    }

    fn mutex_state(&self, handle: Ty) -> Check<Ty> {
        let Ty::Aggregate { id, words: 1 } = handle else {
            return Err("expected core mutex handle".into());
        };
        self.program
            .mutex_states
            .get(&id)
            .copied()
            .ok_or("unknown core mutex type".into())
    }

    fn checked_mutex_callback(&mut self, id: usize, state: Ty, mutable: bool) -> Check<()> {
        let callback = self
            .program
            .functions
            .get(id)
            .ok_or("unknown mutex callback")?;
        let Ty::Aggregate {
            id: state_id,
            words,
        } = state
        else {
            return Err("invalid mutex state".into());
        };
        let borrow = Ty::RecordRef {
            id: state_id,
            words,
            mutable,
        };
        let result = if mutable { Ty::Unit } else { Ty::Bool };
        if Some(id) == self.program.entry
            || callback.host_io
            || !callback.proof.terminates
            || !callback.proof.requires.is_empty()
            || callback.result != result
            || callback.locals.get(..callback.parameters) != Some(&[borrow])
        {
            return Err("invalid core mutex callback".into());
        }
        self.calls.insert(id);
        Ok(())
    }

    fn mutex_call(&mut self, operation: ir::MutexOperation, result: Ty) -> Check<(Ty, Ty)> {
        use ir::MutexOperation::*;
        let handle = operation.handle();
        let state = self.mutex_state(handle)?;
        let Ty::Aggregate { id, words: 1 } = handle else {
            unreachable!()
        };
        let reference = Ty::RecordRef {
            id,
            words: 1,
            mutable: false,
        };
        let argument = match operation {
            Create { invariant, .. } => {
                let error = self.program.mutex_error.ok_or("missing mutex error type")?;
                self.checked_mutex_callback(invariant, state, false)?;
                self.tagged_result(result, &[&[(1, handle)], &[(1, error)]])?;
                state
            }
            Share { .. } => {
                self.tagged_result(result, &[&[], &[(1, handle)]])?;
                reference
            }
            Update { callback, .. } => {
                self.checked_mutex_callback(callback, state, true)?;
                exact(
                    result,
                    self.program
                        .mutex_update
                        .ok_or("missing mutex update type")?,
                )?;
                self.aggregate_shape(result, Shape::Tagged)?;
                reference
            }
            Snapshot { .. } => {
                self.tagged_result(result, &[&[], &[(1, state)]])?;
                reference
            }
            Release { .. } => {
                exact(result, Ty::Unit)?;
                handle
            }
        };
        Ok((argument, result))
    }

    fn scoped_task_result(&self, task: Ty) -> Option<Ty> {
        match task {
            Ty::Aggregate { id, words: 1 } => self.program.task_results.get(&id).copied(),
            _ => None,
        }
    }

    fn task_transferable(&self, ty: Ty) -> bool {
        let mut work = vec![(ty, false)];
        let mut active = BTreeSet::new();
        let mut checked = BTreeSet::new();
        while let Some((ty, finish)) = work.pop() {
            match ty {
                Ty::Unit | Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_) | Ty::ByteRegion => {}
                Ty::Storage { element }
                | Ty::ChannelEndpoint { element, .. }
                | Ty::Array { element, .. } => {
                    work.push((element.ty(), false));
                }
                Ty::Aggregate { id, .. } if self.program.mutex_states.contains_key(&id) => {}
                Ty::Aggregate { id, .. } if !self.program.opaque_types.contains_key(&id) => {
                    if finish {
                        active.remove(&id);
                        checked.insert(id);
                        continue;
                    }
                    if checked.contains(&id) {
                        continue;
                    }
                    if !active.insert(id) {
                        return false;
                    }
                    work.push((ty, true));
                    if let Some(layout) = self.program.owned_aggregates.get(&id) {
                        match &layout.fields {
                            OwnedFields::Record(fields) => {
                                work.extend(fields.iter().rev().map(|&(_, ty)| (ty, false)))
                            }
                            OwnedFields::Tagged(tags) => {
                                work.extend(tags.iter().rev().flat_map(|fields| {
                                    fields.iter().rev().map(|&(_, ty)| (ty, false))
                                }));
                            }
                        }
                    }
                }
                _ => return false,
            }
        }
        true
    }

    fn call_signature(
        &mut self,
        callee: Callee,
        args: &[Expr],
        result: Ty,
    ) -> Check<CallSignature> {
        let worker_args;
        let worker_reads;
        let task_args;
        let mutex_args;
        let (parameters, expected_result, reads, writes, host_io) = match callee {
            Callee::Function(id) => {
                let target = self
                    .program
                    .functions
                    .get(id)
                    .ok_or("invalid call target")?;
                if Some(id) == self.program.entry {
                    return Err("core call targets the process entry point".into());
                }
                self.calls.insert(id);
                self.needs_proof |= !target.proof.requires.is_empty();
                (
                    target
                        .locals
                        .get(..target.parameters)
                        .ok_or("call target is missing parameters")?,
                    target.result,
                    target.reads.as_slice(),
                    target.proof.writes.as_slice(),
                    target.host_io,
                )
            }
            Callee::ParallelEach(id) => {
                let target = self
                    .program
                    .functions
                    .get(id)
                    .ok_or("invalid parallel worker")?;
                let (view, shared) = match target.locals.get(..target.parameters) {
                    Some([view @ Ty::Slice { mutable: true, .. }]) => (*view, None),
                    Some(
                        [
                            view @ Ty::Slice { mutable: true, .. },
                            table @ Ty::Slice { mutable: false, .. },
                        ],
                    ) => (*view, Some(*table)),
                    _ => return Err("invalid parallel worker borrows".into()),
                };
                if Some(id) == self.program.entry
                    || target.result != Ty::Unit
                    || target.host_io
                    || !target.proof.terminates
                    || !target.proof.requires.is_empty()
                {
                    return Err("invalid parallel worker effects or proof obligations".into());
                }
                self.calls.insert(id);
                let mut arguments = vec![view; 2];
                if let Some(table) = shared {
                    arguments.push(table);
                }
                worker_args = arguments;
                let mut reads = Vec::new();
                if target.reads.contains(&0) {
                    reads.extend([0, 1]);
                }
                if shared.is_some() && target.reads.contains(&1) {
                    reads.push(2);
                }
                worker_reads = reads;
                (
                    &worker_args[..],
                    Ty::Bool,
                    &worker_reads[..],
                    if target.proof.writes.is_empty() {
                        &[][..]
                    } else {
                        &[0, 1][..]
                    },
                    true,
                )
            }
            Callee::Spawn { worker, task } => {
                let target = self
                    .program
                    .functions
                    .get(worker)
                    .ok_or("invalid task worker")?;
                let input = match target.locals.get(..target.parameters) {
                    Some([input]) => input,
                    Some([input, token]) if Some(*token) == self.program.cancellation_token => {
                        input
                    }
                    _ => return Err("invalid task worker parameters".into()),
                };
                if Some(worker) == self.program.entry
                    || target.host_io
                    || !target.proof.terminates
                    || !target.proof.requires.is_empty()
                    || input.words() > 7
                    || target.result.words() > ir::CALL_WORD_LIMIT
                    || !self.task_transferable(*input)
                    || !self.task_transferable(target.result)
                    || self.scoped_task_result(task) != Some(target.result)
                {
                    return Err("invalid task worker effects or value types".into());
                }
                self.tagged_result(result, &[&[(1, task)], &[(1, *input)]])?;
                self.calls.insert(worker);
                (std::slice::from_ref(input), result, &[][..], &[][..], true)
            }
            Callee::Join { task, result } => {
                if self.scoped_task_result(task) != Some(result) {
                    return Err("join requires a scoped task with this result type".into());
                }
                task_args = [task];
                (&task_args[..], result, &[][..], &[][..], true)
            }
            Callee::CancellationRequested => {
                let token = self
                    .program
                    .cancellation_token
                    .as_ref()
                    .ok_or("missing cancellation token")?;
                (
                    std::slice::from_ref(token),
                    Ty::Bool,
                    &[0][..],
                    &[][..],
                    false,
                )
            }
            Callee::RequestCancellation { task } => {
                if self.scoped_task_result(task).is_none() {
                    return Err("cancellation requires a scoped task".into());
                }
                let Ty::Aggregate { id, .. } = task else {
                    unreachable!()
                };
                task_args = [Ty::RecordRef {
                    id,
                    words: 1,
                    mutable: false,
                }];
                (&task_args[..], Ty::Unit, &[][..], &[][..], true)
            }
            Callee::Mutex(operation) => {
                let (argument, result) = self.mutex_call(operation, result)?;
                mutex_args = [argument];
                (
                    &mutex_args[..],
                    result,
                    &[][..],
                    &[][..],
                    operation.host_io(),
                )
            }
            Callee::External(import) => {
                let abi = import
                    .external_abi()
                    .ok_or("invalid core external import")?;
                (abi.params, abi.result, abi.reads, abi.writes, true)
            }
            Callee::ReadByte => (&[][..], Ty::Unsigned(16), &[][..], &[][..], false),
            Callee::WriteByte | Callee::WriteErrorByte => {
                (&[Ty::Unsigned(8)][..], Ty::Unit, &[][..], &[][..], false)
            }
        };
        if host_io && !self.function.host_io {
            return Err("external call requires a core host_io effect".into());
        }
        exact(result, expected_result)?;
        let target = match callee {
            Callee::Function(id) => Some(&self.program.functions[id]),
            _ => None,
        };
        let borrowed_result = target.and_then(|function| function.borrowed_result);
        validate_signature(
            parameters,
            expected_result,
            target.is_some(),
            borrowed_result,
        )?;
        if args.len() != parameters.len() {
            return Err("core call argument count differs from its signature".into());
        }
        Ok(CallSignature {
            parameters: parameters.to_vec(),
            reads: reads.to_vec(),
            writes: writes.to_vec(),
            borrowed_result,
        })
    }

    fn require_write(&self, local: usize) -> Check<()> {
        if local < self.function.parameters
            && self.local(local)?.borrow_mutability().is_some()
            && !self.function.proof.writes.contains(&local)
        {
            Err(format!(
                "write through parameter {local} is missing from the core effect summary"
            ))
        } else {
            Ok(())
        }
    }

    fn is_opaque(&self, ty: Ty) -> bool {
        matches!(
            ty,
            Ty::ByteRegion | Ty::Storage { .. } | Ty::ChannelEndpoint { .. }
        ) || matches!(ty, Ty::Aggregate { id, .. } if self.program.opaque_types.contains_key(&id))
    }

    fn is_resource(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Aggregate { id, .. } if self.program.resource_types.contains(&id))
    }

    fn owners(&self, ty: Ty) -> Ownership {
        match ty {
            Ty::Aggregate { id, .. } if self.ownership.contains_key(&id) => self.ownership[&id],
            _ => owner_at(self.program, ty),
        }
    }

    fn is_owned(&self, ty: Ty) -> bool {
        self.owners(ty).all != 0
    }

    fn strict_owner(&self, ty: Ty) -> Option<&'static str> {
        if ty == Ty::ByteRegion {
            Some("byte region")
        } else if matches!(ty, Ty::Storage { .. }) {
            Some("typed storage")
        } else if matches!(ty, Ty::ChannelEndpoint { .. }) {
            Some("channel endpoint")
        } else if self.is_resource(ty) {
            Some("resource")
        } else if self.owners(ty).strict != 0 {
            Some("resource-bearing aggregate")
        } else {
            None
        }
    }

    fn check_field_value(&self, ty: Ty) -> Check<()> {
        if self.is_owned(ty) {
            Err("copyable fields cannot contain owned values".into())
        } else {
            Ok(())
        }
    }

    fn declared_owned_field(&self, record: Ty, at: usize, field: Ty) -> bool {
        let mut pending = vec![(record, at)];
        let mut visited = BTreeSet::new();
        while let Some((record, at)) = pending.pop() {
            if !visited.insert((record, at)) || self.opaque_access(record).is_err() {
                continue;
            }
            let Ty::Aggregate { id, .. } = record else {
                continue;
            };
            let Some(crate::ir::OwnedAggregate {
                fields: OwnedFields::Record(fields),
                ..
            }) = self.program.owned_aggregates.get(&id)
            else {
                continue;
            };
            for &(offset, ty) in fields {
                if at == offset && ty == field {
                    return true;
                }
                if let Some(at) = at.checked_sub(offset) {
                    pending.push((ty, at));
                }
            }
        }
        false
    }

    fn copyable_record_field(
        &self,
        local: usize,
        record: Ty,
        offset: usize,
        field: Ty,
        state: &State,
    ) -> Check<()> {
        self.check_field_value(field)?;
        let width = record_field(record, offset, field)?;
        if let Ty::Aggregate { id, .. } = record
            && self.ownership.contains_key(&id)
        {
            self.check_nested_opaque_access(id, offset..offset + width)?;
            let words = word_mask(offset, width);
            if words & self.owners(record).storage != 0 {
                return Err("copyable field access overlaps owned storage".into());
            }
            // A borrow of the complete record was validated at its origin.
            if self.local(local)?.record_pointee().is_none() {
                state[local].require_words(words)?;
            }
        }
        Ok(())
    }

    fn check_nested_opaque_access(&self, record: usize, accessed: Range<usize>) -> Check<()> {
        let mut pending = vec![(record, 0)];
        while let Some((id, base)) = pending.pop() {
            let Some(crate::ir::OwnedAggregate {
                fields: OwnedFields::Record(fields),
                ..
            }) = self.program.owned_aggregates.get(&id)
            else {
                continue;
            };
            for &(offset, field) in fields {
                let Ty::Aggregate { id: child, .. } = field else {
                    continue;
                };
                let start = base + offset;
                if start.max(accessed.start) < (start + field.words()).min(accessed.end) {
                    self.opaque_access(field)?;
                    pending.push((child, start));
                }
            }
        }
        Ok(())
    }

    fn opaque_access(&self, ty: Ty) -> Check<()> {
        if let Ty::Aggregate { id, .. } = ty
            && let Some(&scope) = self.program.opaque_types.get(&id)
            && self.function.representation_scope != Some(scope)
        {
            Err("typed core accesses a private opaque representation".into())
        } else {
            Ok(())
        }
    }

    fn writable(&self, base: &Expr) -> Check<()> {
        if matches!(base.ty, Ty::Slice { mutable: true, .. })
            || matches!(base.ty, Ty::Array { .. })
                && matches!(base.kind, ExprKind::Local(id) if self.function.mutable_locals.contains(&id))
        {
            Ok(())
        } else {
            Err("write requires mutable array storage or an exclusive slice".into())
        }
    }

    fn record_storage(&mut self, local: usize, state: &State, mutable: bool) -> Check<Ty> {
        let root = self.initialized(local, state)?;
        if mutable
            && !root
                .borrow_mutability()
                .unwrap_or_else(|| self.function.mutable_locals.contains(&local))
        {
            return Err("exclusive record borrow requires mutable storage".into());
        }
        let record = root.record_pointee().unwrap_or(root);
        self.aggregate_shape(record, Shape::Record)?;
        Ok(record)
    }
}

fn resolve_fields(layout: &OwnedFields, tag: Option<u64>) -> Check<&[(usize, Ty)]> {
    match (layout, tag) {
        (OwnedFields::Record(fields), None) => Ok(fields),
        (OwnedFields::Tagged(variants), Some(tag)) => variants
            .get(tag as usize)
            .map(Vec::as_slice)
            .ok_or_else(|| "invalid tag for owned aggregate".into()),
        _ => Err("owned aggregate shape differs from its use".into()),
    }
}

fn validate_signature(
    args: &[Ty],
    result: Ty,
    truss_call: bool,
    borrowed_result: Option<usize>,
) -> Check<()> {
    let valid_result = match borrowed_result {
        Some(parameter) => {
            truss_call
                && matches!(result, Ty::Slice { mutable: false, .. })
                && args.get(parameter) == Some(&result)
        }
        None => owned_value(result),
    };
    if args
        .iter()
        .any(|ty| matches!(ty, Ty::Unit | Ty::Array { .. }))
        || !valid_result
        || args.len() > ir::CALL_PARAMETER_LIMIT
        || (!truss_call
            && (args.iter().map(|ty| ty.words()).sum::<usize>() > ir::CALL_WORD_LIMIT
                || result.words() > ir::CALL_WORD_LIMIT))
    {
        return Err("signature is outside the native core ABI".into());
    }
    Ok(())
}

fn validate_branch_type(ty: Ty) -> Check<()> {
    if owned_value(ty) {
        Ok(())
    } else {
        Err("branch cannot yield array or slice storage".into())
    }
}

fn validate_width(bits: u8) -> Check<()> {
    if matches!(bits, 8 | 16 | 32 | 64) {
        Ok(())
    } else {
        Err(format!("unsupported core integer width {bits}"))
    }
}

fn frame_result(ty: Ty) -> Check<()> {
    if matches!(ty, Ty::FrameResult(_)) {
        Ok(())
    } else {
        Err("expected a nominal frame result".into())
    }
}

fn exact(actual: Ty, expected: Ty) -> Check<()> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!("expected core type {expected:?}, found {actual:?}"))
    }
}

fn integer(ty: Ty) -> bool {
    ty.integer_bits().is_some()
}

fn owned_value(ty: Ty) -> bool {
    ty.borrow_mutability().is_none() && !matches!(ty, Ty::Array { .. })
}

fn element(ty: Ty) -> Check<Ty> {
    ty.sequence_element()
        .map(Element::ty)
        .ok_or_else(|| "expected a core sequence".into())
}

fn project(base: Ty, offset: usize, field: Ty) -> Check<()> {
    if !owned_value(field) {
        return Err("projection requires a by-value field".into());
    }
    record_field(base, offset, field).map(|_| ())
}

fn record_field(base: Ty, offset: usize, field: Ty) -> Check<usize> {
    let width = field
        .record_field_words()
        .ok_or("field has no inline layout")?;
    if !matches!(base, Ty::Aggregate { .. })
        || offset > base.words()
        || width > base.words() - offset
    {
        return Err("field exceeds its core aggregate layout".into());
    }
    Ok(width)
}

fn mark(words: &mut [bool], offset: usize, len: usize) -> Check<()> {
    let range = &mut words[offset..offset + len];
    if range.iter().any(|occupied| *occupied) {
        return Err("core aggregate word ranges overlap".into());
    }
    range.fill(true);
    Ok(())
}

fn binary_type(op: Binary, left: Ty, right: Ty, result: Ty) -> Check<()> {
    if op.shifts() && integer(left) {
        exact(right, Ty::Unsigned(64))?;
        return exact(result, left);
    }
    exact(left, right)?;
    match op {
        Binary::And | Binary::Or => {
            exact(left, Ty::Bool)?;
            exact(result, Ty::Bool)
        }
        Binary::Equal | Binary::NotEqual if left == Ty::Bool || integer(left) => {
            exact(result, Ty::Bool)
        }
        Binary::Less | Binary::LessEqual | Binary::Greater | Binary::GreaterEqual
            if integer(left) =>
        {
            exact(result, Ty::Bool)
        }
        Binary::Add
        | Binary::Subtract
        | Binary::Multiply
        | Binary::Divide
        | Binary::Modulo
        | Binary::BitAnd
        | Binary::BitOr
        | Binary::BitXor
            if integer(left) =>
        {
            exact(result, left)
        }
        _ => Err("operator does not accept these core operand types".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const BYTE: Ty = Ty::Unsigned(8);

    fn number(value: u64, ty: Ty) -> Expr {
        Expr::new(ty, ExprKind::Number(value))
    }

    fn local(id: usize, ty: Ty) -> Expr {
        Expr::new(ty, ExprKind::Local(id))
    }

    fn block(statements: Vec<Stmt>, tail: Option<Expr>) -> Block {
        Block {
            statements,
            tail: tail.map(Box::new),
        }
    }

    fn function(result: Ty, locals: Vec<Ty>, body: Block) -> Function {
        Function {
            name: "test".into(),
            representation_scope: None,
            provider_specialization: None,
            parameters: 0,
            locals,
            mutable_locals: Vec::new(),
            host_io: false,
            reads: Vec::new(),
            has_proof: false,
            proof: Default::default(),
            calls: Vec::new(),
            result,
            borrowed_result: None,
            body,
        }
    }

    fn program(functions: Vec<Function>) -> Program {
        Program {
            functions,
            entry: Some(0),
            opaque_types: BTreeMap::new(),
            resource_types: BTreeSet::new(),
            owned_aggregates: BTreeMap::new(),
            scalar_value_aggregates: Default::default(),
            flat_scalar_records: Default::default(),
            flat_scalar_variants: Default::default(),
            direct_record_fields: Default::default(),
            payload_free_enums: Default::default(),
            checked_integers: BTreeMap::new(),
            buffer_models: Vec::new(),
            proof_lemmas: Vec::new(),
            task_results: Default::default(),
            cancellation_token: None,
            mutex_states: Default::default(),
            mutex_error: None,
            mutex_update: None,
        }
    }

    fn rejects(program: &Program, text: &str) {
        let error = validate(program).unwrap_err();
        assert!(error.contains(text), "{error}");
    }

    #[test]
    fn checks_definite_initialization_at_control_flow_merges() {
        let condition = |other| {
            Expr::new(
                Ty::Unit,
                ExprKind::If {
                    condition: Box::new(number(1, Ty::Bool)),
                    then_body: block(vec![Stmt::Set(0, number(8, BYTE))], None),
                    else_body: other,
                },
            )
        };
        let with = |other| {
            program(vec![function(
                BYTE,
                vec![BYTE],
                block(vec![Stmt::Eval(condition(other))], Some(local(0, BYTE))),
            )])
        };
        rejects(&with(None), "may be uninitialized");
        validate(&with(Some(block(
            vec![Stmt::Return(number(9, BYTE))],
            None,
        ))))
        .unwrap();
    }

    #[test]
    fn checks_call_signature_and_call_graph_metadata() {
        let with = |argument, calls| {
            let call = Expr::new(
                BYTE,
                ExprKind::Call {
                    callee: Callee::Function(1),
                    args: vec![argument],
                },
            );
            let mut caller = function(BYTE, vec![], block(vec![], Some(call)));
            caller.calls = calls;
            let mut callee = function(BYTE, vec![BYTE], block(vec![], Some(local(0, BYTE))));
            callee.parameters = 1;
            program(vec![caller, callee])
        };
        rejects(
            &with(number(1, Ty::Unsigned(16)), vec![1]),
            "expected core type Unsigned(8)",
        );
        rejects(&with(number(1, BYTE), vec![]), "call metadata differs");
        validate(&with(number(1, BYTE), vec![1])).unwrap();
    }

    #[test]
    fn rejects_out_of_range_overlapping_and_conflicting_aggregate_layouts() {
        let ty = Ty::Aggregate { id: 0, words: 1 };
        let with = |tag, fields, offset| {
            let packed = Expr::new(ty, ExprKind::Pack { tag, fields });
            let projection = Expr::new(
                BYTE,
                ExprKind::Project {
                    base: Box::new(local(0, ty)),
                    offset,
                },
            );
            program(vec![function(
                BYTE,
                vec![ty],
                block(vec![Stmt::Set(0, packed)], Some(projection)),
            )])
        };
        rejects(
            &with(None, vec![(0, number(1, BYTE))], 1),
            "exceeds its core aggregate layout",
        );
        rejects(
            &with(None, vec![(0, number(1, BYTE)), (0, number(2, BYTE))], 0),
            "word ranges overlap",
        );
        rejects(
            &with(Some(0), vec![], 0),
            "conflicting record and tag operations",
        );
        validate(&with(None, vec![(0, number(1, BYTE))], 0)).unwrap();
    }

    #[test]
    fn rejects_exclusive_aliases_and_missing_proof_flags() {
        let array = Ty::Array {
            element: Element::Unsigned(8),
            len: 1,
        };
        let exclusive = Ty::Slice {
            element: Element::Unsigned(8),
            mutable: true,
        };
        let shared = Ty::Slice {
            element: Element::Unsigned(8),
            mutable: false,
        };
        let borrow = |ty| Expr::new(ty, ExprKind::Borrow(Box::new(local(0, array))));
        let call = Expr::new(
            Ty::Unit,
            ExprKind::Call {
                callee: Callee::Function(1),
                args: vec![borrow(exclusive), borrow(shared)],
            },
        );
        let init = Expr::new(array, ExprKind::RepeatArray(Box::new(number(1, BYTE))));
        let mut caller = function(
            BYTE,
            vec![array],
            block(
                vec![Stmt::Set(0, init), Stmt::Eval(call)],
                Some(number(0, BYTE)),
            ),
        );
        caller.mutable_locals.push(0);
        caller.calls.push(1);
        let mut callee = function(Ty::Unit, vec![exclusive, shared], block(vec![], None));
        callee.parameters = 2;
        rejects(
            &program(vec![caller, callee]),
            "aliases an exclusive borrow",
        );

        let missing = function(
            BYTE,
            vec![],
            block(
                vec![Stmt::Assert(crate::proof::Predicate::Truth(false))],
                Some(number(0, BYTE)),
            ),
        );
        rejects(&program(vec![missing]), "proof metadata omits obligations");
    }

    #[test]
    fn validates_disjoint_typed_byte_subslices() {
        let array = Ty::Array {
            element: Element::Unsigned(8),
            len: 4,
        };
        let slice = Ty::Slice {
            element: Element::Unsigned(8),
            mutable: true,
        };
        let build = |first_end, second_start| {
            let view = |start, end| {
                Expr::new(
                    slice,
                    ExprKind::Subslice {
                        base: Box::new(Expr::new(
                            slice,
                            ExprKind::Borrow(Box::new(local(0, array))),
                        )),
                        start: Box::new(number(start, Ty::Unsigned(64))),
                        end: Box::new(number(end, Ty::Unsigned(64))),
                    },
                )
            };
            let call = Expr::new(
                Ty::Unit,
                ExprKind::Call {
                    callee: Callee::Function(1),
                    args: vec![view(0, first_end), view(second_start, 4)],
                },
            );
            let init = Expr::new(array, ExprKind::RepeatArray(Box::new(number(0, BYTE))));
            let mut caller = function(
                BYTE,
                vec![array],
                block(
                    vec![Stmt::Set(0, init), Stmt::Eval(call)],
                    Some(number(0, BYTE)),
                ),
            );
            caller.mutable_locals.push(0);
            caller.calls.push(1);
            let mut callee = function(Ty::Unit, vec![slice, slice], block(vec![], None));
            callee.parameters = 2;
            program(vec![caller, callee])
        };

        validate(&build(2, 2)).unwrap();
        validate(&build(1, 3)).unwrap();
        rejects(&build(3, 2), "aliases an exclusive borrow");
    }

    #[test]
    fn validates_exclusive_record_subranges() {
        let pair = Ty::Aggregate { id: 0, words: 2 };
        let cell = Ty::Aggregate { id: 1, words: 1 };
        let reference = Ty::RecordRef {
            id: 1,
            words: 1,
            mutable: true,
        };
        let with = |second, mutable| {
            let item = || {
                Expr::new(
                    cell,
                    ExprKind::Pack {
                        tag: None,
                        fields: vec![(0, number(0, BYTE))],
                    },
                )
            };
            let record = Expr::new(
                pair,
                ExprKind::Pack {
                    tag: None,
                    fields: vec![(0, item()), (1, item())],
                },
            );
            let borrow = |offset| Expr::new(reference, ExprKind::BorrowRecord { local: 0, offset });
            let call = Expr::new(
                Ty::Unit,
                ExprKind::Call {
                    callee: Callee::Function(1),
                    args: vec![borrow(0), borrow(second)],
                },
            );
            let mut caller = function(
                BYTE,
                vec![pair],
                block(
                    vec![Stmt::Set(0, record), Stmt::Eval(call)],
                    Some(number(0, BYTE)),
                ),
            );
            if mutable {
                caller.mutable_locals.push(0);
            }
            caller.calls.push(1);
            let mut callee = function(Ty::Unit, vec![reference, reference], block(vec![], None));
            callee.parameters = 2;
            program(vec![caller, callee])
        };
        validate(&with(1, true)).unwrap();
        rejects(&with(0, true), "aliases an exclusive borrow");
        rejects(&with(2, true), "field exceeds its core aggregate layout");
        rejects(
            &with(1, false),
            "exclusive record borrow requires mutable storage",
        );
    }
    fn on_small_stack(action: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(action)
            .unwrap()
            .join()
            .unwrap();
    }

    fn deep_cast(mut value: Expr, depth: usize) -> Expr {
        for _ in 0..depth {
            value = Expr::new(
                value.ty,
                ExprKind::Cast {
                    value: Box::new(value),
                    checked: true,
                },
            );
        }
        value
    }

    #[test]
    fn validates_deep_operands_calls_and_branch_continuations_on_a_small_stack() {
        on_small_stack(|| {
            let mut value = deep_cast(number(7, BYTE), 10_000);
            for _ in 0..2_000 {
                value = Expr::new(
                    BYTE,
                    ExprKind::Call {
                        callee: Callee::Function(1),
                        args: vec![value],
                    },
                );
            }
            for _ in 0..2_000 {
                value = Expr::new(
                    BYTE,
                    ExprKind::If {
                        condition: Box::new(number(1, Ty::Bool)),
                        then_body: block(vec![], Some(value)),
                        else_body: Some(block(vec![], Some(number(0, BYTE)))),
                    },
                );
            }
            let mut caller = function(BYTE, vec![], block(vec![], Some(value)));
            caller.calls.push(1);
            let mut callee = function(BYTE, vec![BYTE], block(vec![], Some(local(0, BYTE))));
            callee.parameters = 1;
            validate(&program(vec![caller, callee])).unwrap();
        });
    }

    #[test]
    fn validates_wide_arrays_and_match_arms_without_cloning_prefixes() {
        on_small_stack(|| {
            let count = 20_000;
            let array = Ty::Array {
                element: Element::Unsigned(8),
                len: count,
            };
            let values = Expr::new(
                array,
                ExprKind::Array((0..count).map(|_| number(3, BYTE)).collect()),
            );
            let tag = Ty::Aggregate { id: 3, words: 1 };
            let value = Expr::new(
                tag,
                ExprKind::Pack {
                    tag: Some(0),
                    fields: vec![],
                },
            );
            let matched = Expr::new(
                BYTE,
                ExprKind::MatchTag {
                    value: Box::new(value),
                    arms: (0..count)
                        .map(|index| ir::TagArm {
                            tag: index as u64,
                            bindings: vec![],
                            body: block(vec![], Some(number(0, BYTE))),
                        })
                        .collect(),
                },
            );
            validate(&program(vec![function(
                BYTE,
                vec![array],
                block(vec![Stmt::Set(0, values)], Some(matched)),
            )]))
            .unwrap();
        });
    }

    fn unmap(local: usize) -> Expr {
        Expr::new(
            Ty::Unit,
            ExprKind::Call {
                callee: Callee::External(crate::host::Import::MemoryUnmap),
                args: vec![Expr::new(Ty::ByteRegion, ExprKind::MoveLocal(local))],
            },
        )
    }

    #[test]
    fn deep_index_operands_preserve_and_then_release_the_backing_capture() {
        on_small_stack(|| {
            for moves_owner in [false, true] {
                let slice = Ty::Slice {
                    element: Element::Unsigned(8),
                    mutable: false,
                };
                let base = Expr::new(slice, ExprKind::Borrow(Box::new(local(0, Ty::ByteRegion))));
                let index = if moves_owner {
                    Expr::new(
                        Ty::Unsigned(64),
                        ExprKind::If {
                            condition: Box::new(number(1, Ty::Bool)),
                            then_body: block(
                                vec![Stmt::Eval(unmap(0))],
                                Some(number(0, Ty::Unsigned(64))),
                            ),
                            else_body: Some(block(vec![], Some(number(0, Ty::Unsigned(64))))),
                        },
                    )
                } else {
                    number(0, Ty::Unsigned(64))
                };
                let indexed = Expr::new(
                    BYTE,
                    ExprKind::Index {
                        base: Box::new(base),
                        index: Box::new(deep_cast(index, 4_000)),
                        checked: true,
                    },
                );
                let mut checked = function(
                    BYTE,
                    vec![Ty::ByteRegion, BYTE],
                    block(
                        vec![Stmt::Set(1, indexed), Stmt::Eval(unmap(0))],
                        Some(local(1, BYTE)),
                    ),
                );
                checked.parameters = 1;
                checked.host_io = true;
                let value = program(vec![
                    function(BYTE, vec![], block(vec![], Some(number(0, BYTE)))),
                    checked,
                ]);
                if moves_owner {
                    rejects(&value, "storage is captured");
                } else {
                    validate(&value).unwrap();
                }
            }
        });
    }

    fn early_return_operand() -> Expr {
        deep_cast(
            Expr::new(
                BYTE,
                ExprKind::If {
                    condition: Box::new(number(1, Ty::Bool)),
                    then_body: block(vec![Stmt::Return(number(0, BYTE))], None),
                    else_body: Some(block(vec![], Some(number(0, BYTE)))),
                },
            ),
            4_000,
        )
    }

    #[test]
    fn pending_call_arguments_and_packed_fields_survive_deep_continuations() {
        on_small_stack(|| {
            let call = Expr::new(
                Ty::Unit,
                ExprKind::Call {
                    callee: Callee::Function(2),
                    args: vec![
                        Expr::new(Ty::ByteRegion, ExprKind::MoveLocal(0)),
                        early_return_operand(),
                    ],
                },
            );
            let mut caller = function(
                BYTE,
                vec![Ty::ByteRegion],
                block(vec![Stmt::Eval(call)], Some(number(0, BYTE))),
            );
            caller.parameters = 1;
            caller.host_io = true;
            caller.calls.push(2);
            let mut target = function(
                Ty::Unit,
                vec![Ty::ByteRegion, BYTE],
                block(vec![Stmt::Eval(unmap(0))], None),
            );
            target.parameters = 2;
            target.host_io = true;
            rejects(
                &program(vec![
                    function(BYTE, vec![], block(vec![], Some(number(0, BYTE)))),
                    caller,
                    target,
                ]),
                "resource already passed",
            );

            let packed = Ty::Aggregate { id: 7, words: 3 };
            let value = Expr::new(
                packed,
                ExprKind::Pack {
                    tag: None,
                    fields: vec![
                        (0, Expr::new(Ty::ByteRegion, ExprKind::MoveLocal(0))),
                        (2, early_return_operand()),
                    ],
                },
            );
            let mut caller = function(
                BYTE,
                vec![Ty::ByteRegion, packed],
                block(vec![Stmt::Set(1, value)], Some(number(0, BYTE))),
            );
            caller.parameters = 1;
            let mut value = program(vec![
                function(BYTE, vec![], block(vec![], Some(number(0, BYTE)))),
                caller,
            ]);
            value.owned_aggregates.insert(
                7,
                ir::OwnedAggregate {
                    words: 3,
                    fields: OwnedFields::Record(vec![(0, Ty::ByteRegion), (2, BYTE)]),
                },
            );
            rejects(&value, "resource already passed");
        });
    }

    #[test]
    fn opaque_resource_layouts_own_only_direct_storage_fields() {
        let mut value = program(vec![function(
            BYTE,
            vec![],
            block(vec![], Some(number(0, BYTE))),
        )]);
        let storage = Ty::Storage {
            element: ir::Element::Unsigned(8),
        };
        value.opaque_types.insert(7, 0);
        value.resource_types.insert(7);
        value.owned_aggregates.insert(
            7,
            ir::OwnedAggregate {
                words: 6,
                fields: OwnedFields::Record(vec![(0, storage), (3, storage)]),
            },
        );
        validate(&value).unwrap();
        value.owned_aggregates.get_mut(&7).unwrap().fields =
            OwnedFields::Record(vec![(0, storage), (3, Ty::ByteRegion)]);
        rejects(
            &value,
            "opaque resources can own only direct storage fields",
        );
        value.owned_aggregates.insert(
            8,
            ir::OwnedAggregate {
                words: 3,
                fields: OwnedFields::Record(vec![(0, storage)]),
            },
        );
        value.owned_aggregates.get_mut(&7).unwrap().fields =
            OwnedFields::Record(vec![(0, storage), (3, Ty::Aggregate { id: 8, words: 3 })]);
        rejects(
            &value,
            "opaque resources can own only direct storage fields",
        );
    }

    #[test]
    fn validates_opaque_member_loans_and_moves_against_the_nominal_layout() {
        let record = Ty::Aggregate { id: 0, words: 5 };
        let resource = Ty::Aggregate { id: 1, words: 4 };
        let storage = Ty::Storage {
            element: ir::Element::Unsigned(8),
        };
        let borrowed = Ty::RecordRef {
            id: 1,
            words: 4,
            mutable: false,
        };
        let borrower = |offset| {
            Stmt::Eval(Expr::new(
                Ty::Unit,
                ExprKind::Call {
                    callee: Callee::Function(1),
                    args: vec![Expr::new(
                        borrowed,
                        ExprKind::BorrowRecord { local: 0, offset },
                    )],
                },
            ))
        };
        let transfer = || {
            Stmt::Eval(Expr::new(
                Ty::Unit,
                ExprKind::Call {
                    callee: Callee::Function(2),
                    args: vec![Expr::new(
                        resource,
                        ExprKind::MoveField {
                            local: 0,
                            offset: 1,
                        },
                    )],
                },
            ))
        };
        let fixture = |scope, statements| {
            let mut holder = function(Ty::Unit, vec![record], block(statements, None));
            holder.parameters = 1;
            holder.representation_scope = scope;
            holder.calls.extend([1, 2]);
            holder.host_io = true;
            let mut observe = function(Ty::Unit, vec![borrowed], block(vec![], None));
            observe.parameters = 1;
            observe.representation_scope = Some(1);
            let mut close = function(
                Ty::Unit,
                vec![resource],
                block(
                    vec![Stmt::Eval(Expr::new(
                        Ty::Unit,
                        ExprKind::ReleaseStorage {
                            owner: Box::new(Expr::new(
                                storage,
                                ExprKind::MoveField {
                                    local: 0,
                                    offset: 1,
                                },
                            )),
                            return_on_nonempty: false,
                        },
                    ))],
                    None,
                ),
            );
            close.parameters = 1;
            close.representation_scope = Some(1);
            close.host_io = true;
            let mut result = program(vec![holder, observe, close]);
            result.entry = None;
            result.opaque_types.extend([(0, 0), (1, 1)]);
            result.resource_types.extend([0, 1]);
            result.owned_aggregates.insert(
                0,
                ir::OwnedAggregate {
                    words: 5,
                    fields: OwnedFields::Record(vec![(0, BYTE), (1, resource)]),
                },
            );
            result.owned_aggregates.insert(
                1,
                ir::OwnedAggregate {
                    words: 4,
                    fields: OwnedFields::Record(vec![(0, BYTE), (1, storage)]),
                },
            );
            result
        };

        validate(&fixture(Some(0), vec![borrower(1), transfer()])).unwrap();
        rejects(
            &fixture(Some(0), vec![borrower(0), transfer()]),
            "a core opaque borrow requires declared resource storage",
        );
        rejects(
            &fixture(None, vec![borrower(1), transfer()]),
            "typed core accesses a private opaque representation",
        );
        rejects(
            &fixture(Some(0), vec![transfer(), borrower(1)]),
            "field may be uninitialized after a move",
        );
        let private_read = Stmt::Eval(Expr::new(
            BYTE,
            ExprKind::ReadBorrowedField {
                local: 0,
                offset: 1,
            },
        ));
        rejects(
            &fixture(Some(0), vec![borrower(1), private_read, transfer()]),
            "typed core accesses a private opaque representation",
        );
    }

    #[test]
    fn validates_deep_ownership_dependencies_and_rejects_cycles_without_a_depth_cap() {
        on_small_stack(|| {
            let depth = 10_000;
            let mut value = program(vec![function(
                BYTE,
                vec![],
                block(vec![], Some(number(0, BYTE))),
            )]);
            for id in 0..depth {
                let child = if id == 0 {
                    Ty::ByteRegion
                } else {
                    Ty::Aggregate {
                        id: id - 1,
                        words: 2,
                    }
                };
                value.owned_aggregates.insert(
                    id,
                    ir::OwnedAggregate {
                        words: 2,
                        fields: OwnedFields::Record(vec![(0, child)]),
                    },
                );
            }
            validate(&value).unwrap();
            let mut layouts = BTreeMap::new();
            let ownership = BTreeMap::new();
            let checker = Validator {
                program: &value,
                function: &value.functions[0],
                layouts: &mut layouts,
                ownership: &ownership,
                calls: BTreeSet::new(),
                captured_owners: BTreeSet::new(),
                active_views: Vec::new(),
                pending_resources: 0,
                needs_proof: false,
            };
            assert!(checker.task_transferable(Ty::Aggregate {
                id: depth - 1,
                words: 2
            }));
            value.owned_aggregates.get_mut(&0).unwrap().fields = OwnedFields::Record(vec![(
                0,
                Ty::Aggregate {
                    id: depth - 1,
                    words: 2,
                },
            )]);
            rejects(&value, "invalid owned aggregate layout");
        });
    }

    #[test]
    fn validates_moves_through_deep_owned_record_metadata_without_native_recursion() {
        on_small_stack(|| {
            let depth = 20_000;
            let owner = Ty::Aggregate {
                id: depth - 1,
                words: 2,
            };
            let release = Expr::new(
                Ty::Unit,
                ExprKind::Call {
                    callee: Callee::External(crate::host::Import::MemoryUnmap),
                    args: vec![Expr::new(
                        Ty::ByteRegion,
                        ExprKind::MoveField {
                            local: 0,
                            offset: 0,
                        },
                    )],
                },
            );
            let mut dispose = function(
                Ty::Unit,
                vec![owner],
                block(vec![Stmt::Eval(release)], None),
            );
            dispose.parameters = 1;
            dispose.host_io = true;
            let mut value = program(vec![
                function(BYTE, vec![], block(vec![], Some(number(0, BYTE)))),
                dispose,
            ]);
            for id in 0..depth {
                let child = if id == 0 {
                    Ty::ByteRegion
                } else {
                    Ty::Aggregate {
                        id: id - 1,
                        words: 2,
                    }
                };
                value.owned_aggregates.insert(
                    id,
                    ir::OwnedAggregate {
                        words: 2,
                        fields: OwnedFields::Record(vec![(0, child)]),
                    },
                );
            }
            validate(&value).unwrap();

            let Stmt::Eval(release) = &mut value.functions[1].body.statements[0] else {
                unreachable!()
            };
            let ExprKind::Call { args, .. } = &mut release.kind else {
                unreachable!()
            };
            args[0].kind = ExprKind::MoveField {
                local: 0,
                offset: 1,
            };
            rejects(&value, "move requires a declared owned record field");
        });
    }
}
