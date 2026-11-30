// Copyright Bret Taylor

use super::*;

struct CallProgress<'a> {
    args: &'a [Expr],
    signature: CallSignature,
    index: usize,
    borrowed: BTreeSet<usize>,
    captured: Vec<usize>,
    previous_views: usize,
    previous_pending: usize,
}

struct PackProgress<'a> {
    ty: Ty,
    tag: Option<u64>,
    fields: &'a [(usize, Expr)],
    index: usize,
    filled: Vec<bool>,
    declared: Option<Vec<(usize, Ty)>>,
    previous_pending: usize,
}

struct MatchProgress<'a> {
    value_ty: Ty,
    result: Ty,
    arms: &'a [ir::TagArm],
    index: usize,
    base: State,
    combined: Flow,
    tags: BTreeSet<u64>,
}

enum Task<'a> {
    Block(&'a Block, Ty),
    BlockNext(&'a Block, usize, Ty),
    BlockTail(&'a Expr, Ty),
    Statement(&'a Stmt),
    Expr(&'a Expr),
    Value(&'a Expr, Ty),
    ValueFinish,
    Values(&'a [Expr], Ty),
    SetFinish(usize, &'a Expr),
    CaptureFinish(Option<usize>),
    CapturesRestore(BTreeSet<usize>, Vec<(usize, Range<usize>)>),
    HoldReturnedView(&'a Expr),
    ReleaseViews(usize),
    Cleanup(&'a [Stmt], &'a Expr),
    ReturnFinish,
    WhileCondition(&'a Block, State),
    WhileBody(State, State),
    BinaryLeft(Binary, &'a Expr),
    Merge(Flow),
    IfCondition(&'a Block, Option<&'a Block>, Ty),
    IfThen(Option<&'a Block>, Ty, State),
    ResultValue(usize, &'a Block, &'a Block, Ty),
    MatchValue(&'a [ir::TagArm], Ty, Ty),
    MatchNext(MatchProgress<'a>),
    MatchArm(MatchProgress<'a>),
    PackNext(PackProgress<'a>),
    PackField(PackProgress<'a>),
    CallNext(CallProgress<'a>),
    CallArg(CallProgress<'a>),
    InitializeFinish(usize, Element),
    ChannelSendFinish(usize, Element),
}

fn live(flow: &mut Flow) -> Check<State> {
    flow.take()
        .ok_or_else(|| "operand returns instead of yielding a value".into())
}

impl Validator<'_> {
    pub(super) fn walk(&mut self, block: &Block, state: State, result: Ty) -> Check<Flow> {
        let mut tasks = vec![Task::Block(block, result)];
        let mut flow = Some(state);
        while let Some(task) = tasks.pop() {
            match task {
                Task::Value(expression, expected) => {
                    exact(expression.ty, expected)?;
                    tasks.push(Task::ValueFinish);
                    tasks.push(Task::Expr(expression));
                }
                Task::ValueFinish => {
                    if flow.is_none() {
                        return Err("operand returns instead of yielding a value".into());
                    }
                }
                Task::Values(values, expected) => {
                    if let Some((first, rest)) = values.split_first() {
                        tasks.push(Task::Values(rest, expected));
                        tasks.push(Task::Value(first, expected));
                    }
                }
                Task::Block(block, result) => tasks.push(Task::BlockNext(block, 0, result)),
                Task::BlockNext(block, index, result) => {
                    if let Some(statement) = block.statements.get(index) {
                        if flow.is_none() {
                            return Err("statement follows an unconditional return".into());
                        }
                        if matches!(statement, Stmt::ScopeCheck(ScopeCheck::EndLoans)) {
                            if block.tail.is_some() {
                                return Err("cleanup exits cannot fall through".into());
                            }
                            let [cleanups @ .., Stmt::Return(value)] =
                                &block.statements[index + 1..]
                            else {
                                return Err("cleanup exits require an unconditional return".into());
                            };
                            if cleanups.is_empty()
                                || !matches!(
                                    value.kind,
                                    ExprKind::Unit | ExprKind::Local(_) | ExprKind::MoveLocal(_)
                                )
                            {
                                return Err("cleanup exits require a saved return value".into());
                            }
                            tasks.push(Task::CapturesRestore(
                                std::mem::take(&mut self.captured_owners),
                                std::mem::take(&mut self.active_views),
                            ));
                            tasks.push(Task::Cleanup(cleanups, value));
                        } else {
                            tasks.push(Task::BlockNext(block, index + 1, result));
                            tasks.push(Task::Statement(statement));
                        }
                    } else {
                        match (&block.tail, &flow) {
                            (Some(expression), Some(_)) => {
                                tasks.push(Task::BlockTail(expression, result));
                                tasks.push(Task::Expr(expression));
                            }
                            (Some(_), None) => {
                                return Err(
                                    "tail expression follows an unconditional return".into()
                                );
                            }
                            (None, Some(_)) => exact(Ty::Unit, result)?,
                            (None, None) => {}
                        }
                    }
                }
                Task::BlockTail(value, expected) => {
                    if let Some(state) = &flow {
                        exact(value.ty, expected)?;
                        if expected == self.function.result {
                            self.check_result_borrow(value, state)?;
                        }
                    }
                }
                Task::Cleanup(cleanups, value) => {
                    if let Some((cleanup, rest)) = cleanups.split_first() {
                        let Stmt::Eval(call) = cleanup else {
                            return Err("cleanup exits require resolved calls".into());
                        };
                        match &call.kind {
                            ExprKind::Call { .. } => {}
                            ExprKind::Channel(ChannelOperation::CloseSender(owner))
                                if matches!(owner.kind, ExprKind::MoveLocal(_)) => {}
                            ExprKind::ReleaseStorage {
                                owner,
                                return_on_nonempty: false,
                            } if matches!(owner.kind, ExprKind::MoveLocal(_)) => {}
                            _ => return Err("cleanup exits require resolved calls".into()),
                        }
                        tasks.push(Task::Cleanup(rest, value));
                        tasks.push(Task::Value(call, Ty::Unit));
                    } else {
                        self.check_result_borrow(
                            value,
                            flow.as_ref().ok_or("cleanup exit has no live state")?,
                        )?;
                        tasks.push(Task::ReturnFinish);
                        tasks.push(Task::Value(value, self.function.result));
                    }
                }
                Task::CapturesRestore(captured, views) => {
                    self.captured_owners = captured;
                    self.active_views = views;
                }
                Task::HoldReturnedView(value) => {
                    if borrows::is_returned_view(value)
                        && let Some(origin) = borrows::origin(value)
                    {
                        self.active_views.push(origin);
                    }
                }
                Task::ReleaseViews(previous) => self.active_views.truncate(previous),
                Task::CaptureFinish(captured) => {
                    if let Some(local) = captured {
                        self.captured_owners.remove(&local);
                    }
                }
                Task::ReturnFinish => {
                    let state = live(&mut flow)?;
                    self.check_resources_released(&state)?;
                    flow = None;
                }
                Task::SetFinish(id, expression) => {
                    let mut state = live(&mut flow)?;
                    let ty = self.local(id)?;
                    let mutable = self.function.mutable_locals.contains(&id);
                    if state[id].may_own & self.owners(ty).strict != 0
                        && let Some(owner) = self.strict_owner(ty)
                    {
                        return Err(format!(
                            "assignment would discard the {owner} in local {id}"
                        ));
                    }
                    let borrowed_from = if ty.borrow_mutability().is_some() {
                        if ty != self.function.result
                            || id < self.function.parameters
                            || state[id].init != Init::Never
                        {
                            return Err("invalid assignment to a borrowed result temporary".into());
                        }
                        Some(
                            self.check_result_borrow(expression, &state)?
                                .ok_or("borrowed result temporary requires a declared input")?,
                        )
                    } else {
                        None
                    };
                    if ty == Ty::Unit
                        || state[id].init != Init::Never
                            && (!mutable || matches!(ty, Ty::Array { .. }))
                        || matches!(ty, Ty::Array { .. })
                            && !matches!(
                                expression.kind,
                                ExprKind::Array(_) | ExprKind::RepeatArray(_)
                            )
                    {
                        return Err(format!("invalid assignment to local {id}"));
                    }
                    state[id] = LocalState::live(self.owners(ty).all, ty.words());
                    state[id].borrowed_from = borrowed_from;
                    flow = Some(state);
                }
                Task::Statement(statement) => {
                    let state = flow
                        .as_ref()
                        .ok_or("statement follows an unconditional return")?;
                    match statement {
                        Stmt::Set(id, expression) => {
                            let ty = self.local(*id)?;
                            self.check_view_mutation(*id, 0..usize::MAX)?;
                            self.check_owner_available_to_move(*id)?;
                            tasks.push(Task::SetFinish(*id, expression));
                            tasks.push(Task::Value(expression, ty));
                        }
                        Stmt::SetField {
                            local,
                            offset,
                            value,
                        } => {
                            let ty = self.initialized(*local, state)?;
                            if !self.function.mutable_locals.contains(local) {
                                return Err(format!(
                                    "cannot assign a field of immutable local {local}"
                                ));
                            }
                            self.aggregate_shape(ty, Shape::Record)?;
                            self.opaque_access(ty)?;
                            self.check_field_value(value.ty)?;
                            self.copyable_record_field(*local, ty, *offset, value.ty, state)?;
                            let width = record_field(ty, *offset, value.ty)?;
                            self.check_view_mutation(*local, *offset..*offset + width)?;
                            tasks.push(Task::CaptureFinish(self.capture_owner(*local)?));
                            tasks.push(Task::Value(value, value.ty));
                        }
                        Stmt::SetBorrowedField {
                            local,
                            offset,
                            value,
                        } => {
                            let reference = self.initialized(*local, state)?;
                            self.require_write(*local)?;
                            let Ty::RecordRef {
                                id,
                                words,
                                mutable: true,
                            } = reference
                            else {
                                return Err(
                                    "borrowed field write requires an exclusive record reference"
                                        .into(),
                                );
                            };
                            let record = Ty::Aggregate { id, words };
                            self.aggregate_shape(record, Shape::Record)?;
                            self.opaque_access(record)?;
                            self.check_field_value(value.ty)?;
                            self.copyable_record_field(*local, record, *offset, value.ty, state)?;
                            let width = record_field(record, *offset, value.ty)?;
                            self.check_view_mutation(*local, *offset..*offset + width)?;
                            tasks.push(Task::Value(value, value.ty));
                        }
                        Stmt::Store { base, index, value } => {
                            self.writable(base)?;
                            let (local, region) =
                                borrows::origin(base).ok_or("write has no originating storage")?;
                            self.check_view_mutation(local, region)?;
                            self.require_write(local)?;
                            let expected = element(base.ty)?;
                            tasks.push(Task::CaptureFinish(self.capture_owner(local)?));
                            tasks.push(Task::Value(value, expected));
                            tasks.push(Task::Value(index, Ty::Unsigned(64)));
                            tasks.push(Task::Value(base, base.ty));
                        }
                        Stmt::Eval(expression) => {
                            if let Some(owner) = self.strict_owner(expression.ty) {
                                return Err(format!("discarded expression owns a {owner}"));
                            }
                            if !owned_value(expression.ty) {
                                return Err(
                                    "discarded expression carries array or borrowed storage".into(),
                                );
                            }
                            tasks.push(Task::Expr(expression));
                        }
                        Stmt::Assert(predicate) => {
                            predicate.check_range_placement(true)?;
                            self.needs_proof = true;
                        }
                        Stmt::ApplyLemma {
                            requirements,
                            guarantee,
                            ..
                        } => {
                            for condition in requirements {
                                condition.check_requirement_placement()?;
                            }
                            guarantee.check_range_placement(true)?;
                            self.needs_proof = true;
                        }
                        Stmt::ScopeCheck(ScopeCheck::LiveOwner(id)) => {
                            let ty = self.initialized(*id, state)?;
                            if !self.is_owned(ty)
                                || state[*id].require_words(word_mask(0, ty.words())).is_err()
                            {
                                return Err("defer requires a fully live owner".into());
                            }
                        }
                        Stmt::ScopeCheck(ScopeCheck::EndLoans) => {
                            return Err("invalid cleanup exit".into());
                        }
                        Stmt::Return(value) => {
                            self.check_result_borrow(value, state)?;
                            tasks.push(Task::ReturnFinish);
                            tasks.push(Task::Value(value, self.function.result));
                        }
                        Stmt::While {
                            condition,
                            body,
                            proof,
                        } => {
                            self.needs_proof |=
                                !proof.invariants.is_empty() || proof.decreases.is_some();
                            for invariant in &proof.invariants {
                                invariant.check_range_placement(true)?;
                            }
                            let before = live(&mut flow)?;
                            flow = Some(before.clone());
                            tasks.push(Task::WhileCondition(body, before));
                            tasks.push(Task::Value(condition, Ty::Bool));
                        }
                    }
                }
                Task::WhileCondition(body, before) => {
                    let exit = live(&mut flow)?;
                    flow = Some(exit.clone());
                    tasks.push(Task::WhileBody(before, exit));
                    tasks.push(Task::Block(body, Ty::Unit));
                }
                Task::WhileBody(before, exit) => {
                    if let Some(back) = &flow {
                        for (id, (before, after)) in before.iter().zip(back).enumerate() {
                            let ty = self.local(id)?;
                            let strict = self.owners(ty).strict;
                            if ((before.available ^ after.available)
                                | (before.may_own ^ after.may_own))
                                & strict
                                != 0
                                && let Some(owner) = self.strict_owner(ty)
                            {
                                return Err(format!(
                                    "{owner} in local {id} is not balanced across the loop"
                                ));
                            }
                            if before.available & !after.available != 0
                                || before.init == Init::Always
                                    && after.init != Init::Always
                                    && self.is_owned(ty)
                            {
                                return Err(format!(
                                    "owned value in local {id} is not restored before the next iteration"
                                ));
                            }
                        }
                    }
                    flow = merge(Some(exit), flow.take());
                }
                Task::BinaryLeft(op, right) => {
                    if matches!(op, Binary::And | Binary::Or) {
                        let before = live(&mut flow)?;
                        flow = Some(before.clone());
                        tasks.push(Task::Merge(Some(before)));
                    }
                    tasks.push(Task::Value(right, right.ty));
                }
                Task::Merge(previous) => flow = merge(previous, flow.take()),
                Task::IfCondition(yes, no, result) => {
                    let state = live(&mut flow)?;
                    flow = Some(state.clone());
                    tasks.push(Task::IfThen(no, result, state));
                    tasks.push(Task::Block(yes, result));
                }
                Task::IfThen(no, result, state) => {
                    let yes = flow.take();
                    flow = Some(state);
                    if let Some(no) = no {
                        tasks.push(Task::Merge(yes));
                        tasks.push(Task::Block(no, result));
                    } else {
                        exact(result, Ty::Unit)?;
                        flow = merge(yes, flow.take());
                    }
                }
                Task::ResultValue(success, yes, no, result) => {
                    let state = live(&mut flow)?;
                    let mut branch = state.clone();
                    exact(self.bind(success, &mut branch)?, Ty::Unsigned(16))?;
                    flow = Some(branch);
                    tasks.push(Task::IfThen(Some(no), result, state));
                    tasks.push(Task::Block(yes, result));
                }
                Task::InitializeFinish(local, element) => {
                    self.mutable_storage(
                        local,
                        element,
                        flow.as_ref()
                            .ok_or("operand returns instead of yielding a value")?,
                        "initialize_next",
                    )?;
                }
                Task::ChannelSendFinish(local, element) => {
                    exact(
                        self.initialized(
                            local,
                            flow.as_ref()
                                .ok_or("operand returns instead of yielding a value")?,
                        )?,
                        Ty::ChannelEndpoint {
                            element,
                            end: ChannelEnd::Sender,
                        },
                    )?;
                    self.check_owner_available_to_move(local)?;
                }
                Task::PackNext(mut progress) => {
                    if let Some((offset, field)) = progress.fields.get(progress.index) {
                        if progress.declared.is_none() {
                            self.check_field_value(field.ty)?;
                        }
                        let words = if progress.tag.is_some() {
                            project(progress.ty, *offset, field.ty)?;
                            field.ty.words()
                        } else {
                            record_field(progress.ty, *offset, field.ty)?
                        };
                        mark(&mut progress.filled, *offset, words)?;
                        tasks.push(Task::PackField(progress));
                        tasks.push(Task::Value(field, field.ty));
                    } else {
                        self.pending_resources = progress.previous_pending;
                    }
                }
                Task::PackField(mut progress) => {
                    if self
                        .strict_owner(progress.fields[progress.index].1.ty)
                        .is_some()
                    {
                        self.pending_resources += 1;
                    }
                    progress.index += 1;
                    tasks.push(Task::PackNext(progress));
                }
                Task::MatchValue(arms, value_ty, result) => {
                    let state = live(&mut flow)?;
                    tasks.push(Task::MatchNext(MatchProgress {
                        value_ty,
                        result,
                        arms,
                        index: 0,
                        base: state,
                        combined: None,
                        tags: BTreeSet::new(),
                    }));
                }
                Task::MatchNext(mut progress) => {
                    let Ty::Aggregate { id, words } = progress.value_ty else {
                        unreachable!()
                    };
                    let owned_layout = self.program.owned_aggregates.get(&id);
                    if let Some(arm) = progress.arms.get(progress.index) {
                        if !progress.tags.insert(arm.tag) {
                            return Err("duplicate core match tag".into());
                        }
                        let mut branch = progress.base.clone();
                        let mut filled = vec![false; usize::from(words)];
                        filled[0] = true;
                        let declared = owned_layout
                            .map(|layout| resolve_fields(&layout.fields, Some(arm.tag)))
                            .transpose()?;
                        for (id, offset) in &arm.bindings {
                            let ty = self.bind(*id, &mut branch)?;
                            project(progress.value_ty, *offset, ty)?;
                            mark(&mut filled, *offset, ty.words())?;
                            if let Some(declared) = declared {
                                if !declared.contains(&(*offset, ty)) {
                                    return Err(
                                        "owned pattern binding differs from its layout".into()
                                    );
                                }
                            } else if self.is_owned(ty) {
                                return Err("copyable match cannot bind an owner".into());
                            }
                        }
                        if let Some(declared) = declared {
                            for &(offset, ty) in declared {
                                if self.strict_owner(ty).is_some()
                                    && !arm.bindings.iter().any(|(_, at)| *at == offset)
                                {
                                    return Err("match discards an owned payload".into());
                                }
                            }
                        }
                        flow = Some(branch);
                        let result = progress.result;
                        tasks.push(Task::MatchArm(progress));
                        tasks.push(Task::Block(&arm.body, result));
                    } else {
                        if let Some(layout) = owned_layout
                            && let OwnedFields::Tagged(variants) = &layout.fields
                            && variants.len() != progress.tags.len()
                        {
                            return Err("owned match is not exhaustive".into());
                        }
                        flow = progress.combined;
                    }
                }
                Task::MatchArm(mut progress) => {
                    progress.combined = merge(progress.combined, flow.take());
                    progress.index += 1;
                    tasks.push(Task::MatchNext(progress));
                }
                Task::CallNext(progress) => {
                    if let Some(arg) = progress.args.get(progress.index) {
                        let expected = progress.signature.parameters[progress.index];
                        tasks.push(Task::CallArg(progress));
                        tasks.push(Task::Value(arg, expected));
                    } else {
                        borrows::check_call(progress.args)
                            .map_err(|error| format!("core {error}"))?;
                        let state = flow
                            .as_ref()
                            .ok_or("operand returns instead of yielding a value")?;
                        for local in progress.borrowed {
                            self.initialized(local, state)?;
                        }
                        for local in progress.captured {
                            self.captured_owners.remove(&local);
                        }
                        self.active_views.truncate(progress.previous_views);
                        self.pending_resources = progress.previous_pending;
                    }
                }
                Task::CallArg(mut progress) => {
                    let index = progress.index;
                    let arg = &progress.args[index];
                    let expected = progress.signature.parameters[index];
                    if self.strict_owner(expected).is_some() {
                        self.pending_resources += 1;
                    }
                    if progress.signature.writes.contains(&index) {
                        let (local, _) = borrows::origin(arg)
                            .ok_or("call write effect has no originating storage")?;
                        self.require_write(local)?;
                    }
                    if progress.signature.reads.contains(&index)
                        && let Some((local, _)) = borrows::origin(arg)
                        && local < self.function.parameters
                        && self.local(local)?.borrow_mutability().is_some()
                        && !self.function.reads.contains(&local)
                    {
                        return Err(format!(
                            "read through parameter {local} is missing from the core effect summary"
                        ));
                    }
                    if expected.borrow_mutability().is_some()
                        && let Some((id, region)) = borrows::origin(arg)
                    {
                        if expected.borrow_mutability() == Some(true) {
                            self.check_view_mutation(id, region.clone())?;
                        }
                        if progress.signature.borrowed_result == Some(index)
                            || borrows::is_returned_view(arg)
                        {
                            self.active_views.push((id, region));
                        }
                        progress.borrowed.insert(id);
                        if let Some(local) = self.capture_owner(id)? {
                            progress.captured.push(local);
                        }
                    }
                    progress.index += 1;
                    tasks.push(Task::CallNext(progress));
                }
                Task::Expr(expression) => {
                    let ty = expression.ty;
                    self.ty(ty)?;
                    if expression.borrowed_argument.is_some()
                        && !matches!(expression.kind, ExprKind::Call { .. })
                    {
                        return Err("borrowed argument metadata requires a call".into());
                    }
                    match &expression.kind {
                        ExprKind::Unit
                        | ExprKind::Number(_)
                        | ExprKind::Local(_)
                        | ExprKind::MoveLocal(_)
                        | ExprKind::MoveField { .. }
                        | ExprKind::Consume(_)
                        | ExprKind::BorrowRecord { .. }
                        | ExprKind::ReadBorrowedField { .. }
                        | ExprKind::RecordArray { .. }
                        | ExprKind::StorageExtent { .. }
                        | ExprKind::PopStorage { .. }
                        | ExprKind::TransferStorage { .. }
                        | ExprKind::ResultError => {
                            flow = self.leaf_expr(expression, live(&mut flow)?)?;
                        }
                        ExprKind::Array(values) => {
                            let Ty::Array { element, len } = ty else {
                                return Err("array initializer requires an array type".into());
                            };
                            if values.len() != len {
                                return Err(
                                    "array initializer length differs from its core type".into()
                                );
                            }
                            tasks.push(Task::Values(values, element.ty()));
                        }
                        ExprKind::RepeatArray(value) => {
                            let Ty::Array { element, .. } = ty else {
                                return Err("array repetition requires an array type".into());
                            };
                            tasks.push(Task::Value(value, element.ty()));
                        }
                        ExprKind::Borrow(base) => {
                            let Ty::Slice {
                                element: view_element,
                                mutable,
                            } = ty
                            else {
                                return Err("borrow must produce a slice".into());
                            };
                            let owned_element = match base.ty {
                                Ty::ByteRegion => Some(Element::Unsigned(8)),
                                Ty::Storage { element } if !element.owned() => Some(element),
                                _ => None,
                            };
                            if let Some(element) = owned_element {
                                let ExprKind::Local(local) = base.kind else {
                                    return Err(
                                        "an owned sequence borrow requires a named owner".into()
                                    );
                                };
                                exact(
                                    self.initialized(
                                        local,
                                        flow.as_ref()
                                            .ok_or("operand returns instead of yielding a value")?,
                                    )?,
                                    base.ty,
                                )?;
                                exact(view_element.ty(), element.ty())?;
                                if mutable && !self.function.mutable_locals.contains(&local) {
                                    return Err("an exclusive owned sequence borrow requires a mutable owner".into());
                                }
                            } else {
                                exact(element(base.ty)?, view_element.ty())?;
                                if mutable {
                                    self.writable(base)?;
                                }
                                if !matches!(
                                    base.kind,
                                    ExprKind::Local(_)
                                        | ExprKind::Array(_)
                                        | ExprKind::RepeatArray(_)
                                ) {
                                    return Err("borrow requires a local or array literal".into());
                                }
                                tasks.push(Task::Value(base, base.ty));
                            }
                        }
                        ExprKind::Binary {
                            op, left, right, ..
                        } => {
                            if matches!(op, Binary::Equal | Binary::NotEqual)
                                && matches!(left.ty, Ty::Aggregate { words: 1, .. })
                            {
                                if self.is_opaque(left.ty) {
                                    return Err(
                                        "equality cannot inspect an opaque core value".into()
                                    );
                                }
                                exact(left.ty, right.ty)?;
                                exact(ty, Ty::Bool)?;
                                self.aggregate_shape(left.ty, Shape::Tagged)?;
                            } else {
                                binary_type(*op, left.ty, right.ty, ty)?;
                            }
                            tasks.push(Task::BinaryLeft(*op, right));
                            tasks.push(Task::Value(left, left.ty));
                        }
                        ExprKind::Cast { value, .. } => {
                            if !integer(ty) || !integer(value.ty) {
                                return Err("conversion requires unsigned integer types".into());
                            }
                            tasks.push(Task::Value(value, value.ty));
                        }
                        ExprKind::Reinterpret(value) => {
                            if ty.integer_bits().is_none()
                                || ty.integer_bits() != value.ty.integer_bits()
                            {
                                return Err(
                                    "core reinterpretation requires equal integer widths".into()
                                );
                            }
                            tasks.push(Task::Value(value, value.ty));
                        }
                        ExprKind::WrappingInteger { op, left, right } => {
                            if !matches!(op, Binary::Add | Binary::Subtract | Binary::Multiply)
                                || !integer(ty)
                            {
                                return Err("invalid wrapping integer operation".into());
                            }
                            tasks.push(Task::Value(right, ty));
                            tasks.push(Task::Value(left, ty));
                        }
                        ExprKind::CheckedInteger { op, target, args } => {
                            let Ty::Aggregate { id, words: 2 } = ty else {
                                return Err("invalid checked integer result shape".into());
                            };
                            if !integer(*target)
                                || self.program.checked_integers.get(&id) != Some(target)
                            {
                                return Err("invalid checked integer result type".into());
                            }
                            self.aggregate_shape(ty, Shape::Tagged)?;
                            match (op, args.as_slice()) {
                                (CheckedOperation::Convert, [value]) if integer(value.ty) => {
                                    tasks.push(Task::Value(value, value.ty))
                                }
                                (
                                    CheckedOperation::Binary(
                                        Binary::Add
                                        | Binary::Subtract
                                        | Binary::Multiply
                                        | Binary::Divide
                                        | Binary::Modulo,
                                    ),
                                    [_, _],
                                ) => tasks.push(Task::Values(args, *target)),
                                _ => return Err("invalid checked integer operation".into()),
                            }
                        }
                        ExprKind::AllocateStorage {
                            element,
                            error,
                            capacity,
                        } => {
                            if !self.function.host_io {
                                return Err(
                                    "storage allocation requires a core host_io effect".into()
                                );
                            }
                            self.storage_layout(*element)?;
                            self.aggregate_shape(ty, Shape::Tagged)?;
                            self.aggregate_shape(*error, Shape::Tagged)?;
                            let Ty::Aggregate { id, words: 4 } = ty else {
                                return Err("invalid typed storage allocation result".into());
                            };
                            let valid = matches!(self.program.owned_aggregates.get(&id),
                                Some(layout) if matches!(&layout.fields, OwnedFields::Tagged(tags)
                                    if tags == &[vec![(1, Ty::Storage { element: *element })], vec![(1, *error)]]));
                            if !valid || error.words() != 1 {
                                return Err(
                                    "typed storage allocation has the wrong result layout".into()
                                );
                            }
                            tasks.push(Task::Value(capacity, Ty::Unsigned(64)));
                        }
                        ExprKind::InitializeStorage {
                            local,
                            element,
                            value,
                            return_on_full,
                        } => {
                            if *return_on_full {
                                self.tagged_result(ty, &[&[(1, Ty::Unit)], &[(1, element.ty())]])?;
                            } else {
                                exact(ty, Ty::Bool)?;
                                if element.owned() {
                                    return Err(
                                        "infallible element discard cannot consume owners".into()
                                    );
                                }
                            }
                            tasks.push(Task::InitializeFinish(*local, *element));
                            tasks.push(Task::Value(value, element.ty()));
                        }
                        ExprKind::ReleaseStorage {
                            owner,
                            return_on_nonempty,
                        } => {
                            let Ty::Storage { element } = owner.ty else {
                                return Err("storage release requires a storage owner".into());
                            };
                            if !self.function.host_io {
                                return Err("storage release requires a core host_io effect".into());
                            }
                            if *return_on_nonempty {
                                self.tagged_result(ty, &[&[], &[(1, owner.ty)]])?;
                            } else {
                                exact(ty, Ty::Unit)?;
                                if element.owned() {
                                    return Err("unconditional release cannot discard storage containing owners".into());
                                }
                            }
                            tasks.push(Task::Value(owner, owner.ty));
                        }
                        ExprKind::Call { callee, args } => {
                            let signature = self.call_signature(*callee, args, ty)?;
                            if signature.borrowed_result != expression.borrowed_argument {
                                return Err(
                                    "returned borrow differs from the core call signature".into()
                                );
                            }
                            tasks.push(Task::CallNext(CallProgress {
                                args,
                                signature,
                                index: 0,
                                borrowed: BTreeSet::new(),
                                captured: Vec::new(),
                                previous_views: self.active_views.len(),
                                previous_pending: self.pending_resources,
                            }));
                        }
                        ExprKind::Len(value) => {
                            exact(ty, Ty::Unsigned(64))?;
                            element(value.ty)?;
                            tasks.push(Task::Value(value, value.ty));
                        }
                        ExprKind::Subslice { base, start, end } => {
                            if !matches!(ty, Ty::Slice { .. }) {
                                return Err("core slice range requires a slice type".into());
                            }
                            tasks.push(Task::CaptureFinish(self.capture_storage(base)?));
                            tasks.push(Task::ReleaseViews(self.active_views.len()));
                            tasks.push(Task::Value(end, Ty::Unsigned(64)));
                            tasks.push(Task::Value(start, Ty::Unsigned(64)));
                            tasks.push(Task::HoldReturnedView(base));
                            tasks.push(Task::Value(base, ty));
                        }
                        ExprKind::Index { base, index, .. } => {
                            exact(ty, element(base.ty)?)?;
                            tasks.push(Task::CaptureFinish(self.capture_storage(base)?));
                            tasks.push(Task::ReleaseViews(self.active_views.len()));
                            tasks.push(Task::Value(index, Ty::Unsigned(64)));
                            tasks.push(Task::HoldReturnedView(base));
                            tasks.push(Task::Value(base, base.ty));
                        }
                        ExprKind::If {
                            condition,
                            then_body,
                            else_body,
                        } => {
                            validate_branch_type(ty)?;
                            tasks.push(Task::IfCondition(then_body, else_body.as_ref(), ty));
                            tasks.push(Task::Value(condition, Ty::Bool));
                        }
                        ExprKind::MatchResult {
                            value,
                            success,
                            success_body,
                            error_body,
                        } => {
                            validate_branch_type(ty)?;
                            frame_result(value.ty)?;
                            tasks.push(Task::ResultValue(*success, success_body, error_body, ty));
                            tasks.push(Task::Value(value, value.ty));
                        }
                        ExprKind::Pack { tag, fields } => {
                            self.opaque_access(ty)?;
                            if tag.is_some() && self.is_opaque(ty) {
                                return Err("an opaque representation must be a record".into());
                            }
                            let Ty::Aggregate { id, words } = ty else {
                                return Err("packing requires an aggregate type".into());
                            };
                            self.aggregate_shape(
                                ty,
                                if tag.is_some() {
                                    Shape::Tagged
                                } else {
                                    Shape::Record
                                },
                            )?;
                            let mut filled = vec![false; usize::from(words)];
                            if tag.is_some() {
                                filled[0] = true;
                            }
                            let declared = self
                                .program
                                .owned_aggregates
                                .get(&id)
                                .map(|layout| resolve_fields(&layout.fields, *tag))
                                .transpose()?;
                            if let Some(declared) = declared
                                && (declared.len() != fields.len()
                                    || !declared.iter().all(|(offset, ty)| {
                                        fields.iter().any(|(actual, field)| {
                                            actual == offset && field.ty == *ty
                                        })
                                    }))
                            {
                                return Err(
                                    "owned aggregate construction differs from its layout".into()
                                );
                            }
                            tasks.push(Task::PackNext(PackProgress {
                                ty,
                                tag: *tag,
                                fields,
                                index: 0,
                                filled,
                                declared: declared.map(<[_]>::to_vec),
                                previous_pending: self.pending_resources,
                            }));
                        }
                        ExprKind::Project { base, offset } => {
                            if self.is_owned(ty) {
                                return Err("projection cannot copy an owned value".into());
                            }
                            self.opaque_access(base.ty)?;
                            if self.strict_owner(base.ty).is_some() {
                                return Err(
                                    "resource projection requires named or borrowed storage".into(),
                                );
                            }
                            self.aggregate_shape(base.ty, Shape::Record)?;
                            project(base.ty, *offset, ty)?;
                            tasks.push(Task::Value(base, base.ty));
                        }
                        ExprKind::MatchTag { value, arms } => {
                            validate_branch_type(ty)?;
                            if self.is_opaque(value.ty) {
                                return Err("cannot match the tag of an opaque value".into());
                            }
                            self.aggregate_shape(value.ty, Shape::Tagged)?;
                            if !matches!(value.ty, Ty::Aggregate { .. }) {
                                return Err("tag match requires an aggregate value".into());
                            }
                            if arms.is_empty() {
                                return Err("tag match requires at least one arm".into());
                            }
                            tasks.push(Task::MatchValue(arms, value.ty, ty));
                            tasks.push(Task::Value(value, value.ty));
                        }
                        ExprKind::ResultSuccess(value) => {
                            frame_result(ty)?;
                            tasks.push(Task::Value(value, Ty::Unsigned(16)));
                        }
                        ExprKind::Channel(operation) => match operation {
                            ChannelOperation::Allocate {
                                element,
                                pair,
                                error,
                                capacity,
                            } => {
                                if !self.function.host_io {
                                    return Err(
                                        "channel allocation requires a core host_io effect".into(),
                                    );
                                }
                                let sender = Ty::ChannelEndpoint {
                                    element: *element,
                                    end: ChannelEnd::Sender,
                                };
                                let receiver = Ty::ChannelEndpoint {
                                    element: *element,
                                    end: ChannelEnd::Receiver,
                                };
                                self.ty(sender)?;
                                self.aggregate_shape(*pair, Shape::Record)?;
                                self.aggregate_shape(*error, Shape::Tagged)?;
                                let Ty::Aggregate { id, words: 4 } = pair else {
                                    return Err("invalid channel pair width".into());
                                };
                                let valid = matches!(self.program.owned_aggregates.get(id), Some(layout)
                                        if matches!(&layout.fields, OwnedFields::Record(fields)
                                            if fields.len() == 2 && fields.contains(&(0, sender)) && fields.contains(&(2, receiver))));
                                if !valid || error.words() != 1 {
                                    return Err("invalid channel allocation result layout".into());
                                }
                                self.tagged_result(ty, &[&[(1, *pair)], &[(1, *error)]])?;
                                tasks.push(Task::Value(capacity, Ty::Unsigned(64)));
                            }
                            ChannelOperation::Send {
                                sender,
                                element,
                                value,
                            } => {
                                let payload = element.ty();
                                self.tagged_result(ty, &[&[], &[(1, payload)], &[(1, payload)]])?;
                                tasks.push(Task::ChannelSendFinish(*sender, *element));
                                tasks.push(Task::Value(value, payload));
                            }
                            ChannelOperation::Receive { receiver, element }
                            | ChannelOperation::RequestClose { receiver, element } => {
                                if matches!(operation, ChannelOperation::Receive { .. }) {
                                    self.tagged_result(ty, &[&[(1, element.ty())], &[], &[]])?;
                                } else {
                                    exact(ty, Ty::Unit)?;
                                }
                                exact(
                                    self.initialized(
                                        *receiver,
                                        flow.as_ref()
                                            .ok_or("operand returns instead of yielding a value")?,
                                    )?,
                                    Ty::ChannelEndpoint {
                                        element: *element,
                                        end: ChannelEnd::Receiver,
                                    },
                                )?;
                                self.check_owner_available_to_move(*receiver)?;
                            }
                            ChannelOperation::CloseSender(owner) => {
                                exact(ty, Ty::Unit)?;
                                if !matches!(
                                    owner.ty,
                                    Ty::ChannelEndpoint {
                                        end: ChannelEnd::Sender,
                                        ..
                                    }
                                ) {
                                    return Err("close_sender requires a sender".into());
                                }
                                tasks.push(Task::Value(owner, owner.ty));
                            }
                            ChannelOperation::CloseReceiver(owner) => {
                                if !self.function.host_io
                                    || !matches!(
                                        owner.ty,
                                        Ty::ChannelEndpoint {
                                            end: ChannelEnd::Receiver,
                                            ..
                                        }
                                    )
                                {
                                    return Err("try_close_receiver requires a receiver and a core host_io effect".into());
                                }
                                self.tagged_result(ty, &[&[], &[(1, owner.ty)]])?;
                                tasks.push(Task::Value(owner, owner.ty));
                            }
                        },
                    }
                }
            }
        }
        Ok(flow)
    }

    fn capture_owner(&mut self, local: usize) -> Check<Option<usize>> {
        Ok(
            (self.is_owned(self.local(local)?) && self.captured_owners.insert(local))
                .then_some(local),
        )
    }

    fn capture_storage(&mut self, base: &Expr) -> Check<Option<usize>> {
        if let Some((local, _)) = borrows::origin(base) {
            self.capture_owner(local)
        } else {
            Ok(None)
        }
    }
}
