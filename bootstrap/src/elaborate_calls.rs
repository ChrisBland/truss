// Copyright Bret Taylor

//! Call preparation resolves operand types and authority before scheduling
//! source children. Completion consumes already elaborated operands, so nested
//! intrinsic and ordinary calls share the elaborator's heap continuation stack.

use super::*;

pub(super) enum Plan<'a> {
    Call(Callee, Signature, &'a [Expr]),
    Pack(Ty, Tag<'a>),
    Unary(Unary<'a>, &'a Expr, Option<Ty>),
    Binary(BinaryOp<'a>, &'a Expr, &'a Expr, Option<Ty>, bool),
}

pub(super) enum Unary<'a> {
    Cast(Ty),
    Convert {
        target: Ty,
        reinterpret: bool,
        name: &'a str,
    },
    Integer {
        op: Binary,
        checked: bool,
        name: &'a str,
    },
    BitNot,
    FrameSuccess(Ty),
    Write(Callee),
    AllocateStorage(Element),
    InitializeStorage {
        local: usize,
        element: Element,
        return_on_full: bool,
    },
    ReleaseStorage {
        return_on_nonempty: bool,
        name: &'a str,
    },
    AllocateChannel {
        element: Element,
        pair: Ty,
        error: Ty,
        result: Ty,
    },
    Send {
        sender: usize,
        element: Element,
    },
    CloseChannel(&'a str),
    CreateMutex(&'a str),
    ReleaseMutex,
    Spawn {
        worker: usize,
        kind: Ty,
        output: Ty,
    },
    Join,
}

pub(super) enum BinaryOp<'a> {
    Integer {
        op: Binary,
        checked: bool,
        name: &'a str,
    },
    Bit {
        op: Binary,
        name: &'a str,
    },
}

pub(super) fn second_type(kind: &BinaryOp<'_>, first: Ty) -> Ty {
    if matches!(kind, BinaryOp::Bit { op, .. } if op.shifts()) {
        Ty::Unsigned(64)
    } else {
        first
    }
}

pub(super) fn prepare<'a>(
    builder: &mut Builder<'a, '_>,
    path: &'a [String],
    types: &[syntax::Type],
    args: &'a [Expr],
    scope: &Scope<'a>,
    expected: Option<Ty>,
) -> Check<Option<Plan<'a>>> {
    if let [name] = path
        && (early_builtin(name)
            || matches!(name.as_str(), "spawn" | "join") && builder.lookup_callable(path).is_none())
    {
        if let Some(plan) = builtin_plan(builder, name, types, args, scope, expected)? {
            return Ok(Some(plan));
        }
        return Ok(None);
    }
    if !types.is_empty() {
        let Some(Callable::Generic(template)) = builder.lookup_callable(path) else {
            return Err(format!("{} is not a generic function", path.join(".")).into());
        };
        let mut arguments = Vec::new();
        for ty in types {
            let ty =
                builder
                    .types
                    .ty_with_parameters(ty, builder.aliases, builder.type_parameters)?;
            if !matches!(
                ty,
                Ty::Bool
                    | Ty::Unsigned(_)
                    | Ty::Signed(_)
                    | Ty::Aggregate { .. }
                    | Ty::FrameResult(_)
                    | Ty::ByteRegion
                    | Ty::Storage { .. }
                    | Ty::ChannelEndpoint { .. }
            ) {
                return Err("generic function type arguments must be by-value types".into());
            }
            arguments.push(ty);
        }
        let target = builder.registry.specialize(
            template,
            arguments,
            builder.types,
            builder.definition,
            types,
        )?;
        let signature = builder.registry.definitions[target].signature.clone();
        return checked(builder, Callee::Function(target), signature, path, args).map(Some);
    }
    let constructor = match path {
        [name] if name != "consume" && !builder.ordinary.contains_key(name.as_str()) => {
            builder.types.constructor(None, expected, name)?
        }
        [qualifier, name] if !builder.aliases.contains_key(qualifier.as_str()) => {
            builder.types.constructor(Some(qualifier), expected, name)?
        }
        _ => None,
    };
    if let Some((ty, tag)) = constructor {
        return Ok(Some(Plan::Pack(ty, tag)));
    }
    if matches!(path, [name] if matches!(name.as_str(), "Success" | "Error")) {
        let [name] = path else { unreachable!() };
        if name == "Success" {
            let ty = expected.unwrap_or(builder.signature.result);
            if matches!(ty, Ty::FrameResult(_)) {
                let [argument] = args else {
                    return Err("Success requires one value".into());
                };
                return Ok(Some(Plan::Unary(
                    Unary::FrameSuccess(ty),
                    argument,
                    Some(Ty::Unsigned(16)),
                )));
            }
        }
        return Ok(None);
    }
    if let [name] = path {
        if let Some(plan) = builtin_plan(builder, name, types, args, scope, expected)? {
            return Ok(Some(plan));
        }
        if builtin(name) {
            return Ok(None);
        }
    }
    let (callee, signature) = builder.resolve_call(path)?;
    checked(builder, callee, signature, path, args).map(Some)
}

fn checked<'a>(
    builder: &mut Builder<'a, '_>,
    callee: Callee,
    signature: Signature,
    path: &[String],
    args: &'a [Expr],
) -> Check<Plan<'a>> {
    if signature.args.len() != args.len() {
        return Err(format!(
            "{} expects {} arguments",
            path.join("."),
            signature.args.len()
        )
        .into());
    }
    builder.check_call_effects(callee, &signature, path)?;
    Ok(Plan::Call(callee, signature, args))
}

fn builtin_plan<'a>(
    builder: &mut Builder<'a, '_>,
    name: &'a str,
    types: &[syntax::Type],
    args: &'a [Expr],
    scope: &Scope<'a>,
    expected: Option<Ty>,
) -> Check<Option<Plan<'a>>> {
    let unary = |kind, source, hint| Ok(Some(Plan::Unary(kind, source, hint)));
    match name {
        "channel" => {
            let ([ty], [capacity]) = (types, args) else {
                return Err("channel requires one element type and one capacity".into());
            };
            if !builder.signature.host_io {
                return Err(Error::new(
                    Code::UndeclaredEffect,
                    "channel requires host_io",
                ));
            }
            let element =
                builder
                    .types
                    .channel_element(ty, builder.aliases, builder.type_parameters)?;
            let pair = builder.types.channel_type("Channel", element)?;
            let error = builder.types.allocation_error();
            let result = builder.types.result(pair, error)?;
            return unary(
                Unary::AllocateChannel {
                    element,
                    pair,
                    error,
                    result,
                },
                capacity,
                Some(Ty::Unsigned(64)),
            );
        }
        "try_send" => {
            let ([], [Expr::Name(sender), value]) = (types, args) else {
                return Err("try_send requires a named sender and one value".into());
            };
            let sender = lookup(scope, sender)?;
            let Ty::ChannelEndpoint {
                element,
                end: ChannelEnd::Sender,
            } = sender.ty
            else {
                return Err("try_send requires a sender".into());
            };
            return unary(
                Unary::Send {
                    sender: sender.id,
                    element,
                },
                value,
                Some(element.ty()),
            );
        }
        "close_sender" | "try_close_receiver" => {
            let ([], [endpoint]) = (types, args) else {
                return Err(format!("{name} requires one endpoint").into());
            };
            return unary(Unary::CloseChannel(name), endpoint, None);
        }
        "allocate" => {
            let ([ty], [capacity]) = (types, args) else {
                return Err("allocate requires one element type and a capacity".into());
            };
            if !builder.signature.host_io {
                return Err(Error::new(
                    Code::UndeclaredEffect,
                    "allocate requires host_io",
                ));
            }
            let element =
                builder
                    .types
                    .storage_element(ty, builder.aliases, builder.type_parameters)?;
            return unary(
                Unary::AllocateStorage(element),
                capacity,
                Some(Ty::Unsigned(64)),
            );
        }
        "initialize_next" | "try_initialize_next" => {
            let ([], [owner, value]) = (types, args) else {
                return Err(
                    format!("{name} requires a mutable named storage owner and one value").into(),
                );
            };
            let (local, element) = builder.mutable_storage(owner, scope, name)?;
            let return_on_full = name == "try_initialize_next";
            if !return_on_full && element.owned() {
                return Err("initialize_next requires copyable elements; use try_initialize_next for owners".into());
            }
            return unary(
                Unary::InitializeStorage {
                    local,
                    element,
                    return_on_full,
                },
                value,
                Some(element.ty()),
            );
        }
        "release_storage" | "release_empty_storage" => {
            let ([], [owner]) = (types, args) else {
                return Err(format!("{name} requires one storage owner").into());
            };
            if !builder.signature.host_io {
                return Err(Error::new(
                    Code::UndeclaredEffect,
                    format!("{name} requires host_io"),
                ));
            }
            return unary(
                Unary::ReleaseStorage {
                    return_on_nonempty: name == "release_empty_storage",
                    name,
                },
                owner,
                None,
            );
        }
        "reinterpret_bits" | "checked_convert" => {
            let ([ty], [arg]) = (types, args) else {
                return Err(format!("{name} takes one integer type and one value").into());
            };
            let target =
                builder
                    .types
                    .ty_with_parameters(ty, builder.aliases, builder.type_parameters)?;
            return unary(
                Unary::Convert {
                    target,
                    reinterpret: name == "reinterpret_bits",
                    name,
                },
                arg,
                None,
            );
        }
        _ => {}
    }
    if let Some((op, checked, unary_op)) = integer_intrinsic(name) {
        if !types.is_empty() || args.len() != if unary_op { 1 } else { 2 } {
            return Err(
                format!("{name} has an invalid number of type arguments or operands").into(),
            );
        }
        let hint = if checked {
            expected
                .and_then(|ty| builder.types.tags(ty).ok())
                .and_then(|tags| tags.iter().find(|tag| tag.name == "Success"))
                .and_then(|tag| tag.fields.first())
                .map(|field| field.ty)
                .filter(|ty| integer(*ty))
        } else {
            expected.filter(|ty| integer(*ty))
        };
        if unary_op {
            return unary(Unary::Integer { op, checked, name }, &args[0], hint);
        }
        let right_first = is_integer_literal(&args[0]) && !is_integer_literal(&args[1]);
        let (first, second) = if right_first {
            (&args[1], &args[0])
        } else {
            (&args[0], &args[1])
        };
        return Ok(Some(Plan::Binary(
            BinaryOp::Integer { op, checked, name },
            first,
            second,
            hint,
            right_first,
        )));
    }
    if !types.is_empty() {
        return Ok(None);
    }
    if name == "parallel_each" {
        return parallel_plan(builder, args).map(Some);
    }
    if name == "cancellation_requested" {
        let token = builder.types.cancellation_reference();
        let signature = Signature {
            args: vec![token],
            result: Ty::Bool,
            access: vec![Access {
                read: true,
                write: false,
            }],
            stdin: false,
            stdout: false,
            preserves_stdout: false,
            stderr: false,
            host_io: false,
            has_requirements: false,
            borrowed_result: None,
        };
        if args.len() != 1 {
            return Err("cancellation_requested expects 1 arguments".into());
        }
        return Ok(Some(Plan::Call(
            Callee::CancellationRequested,
            signature,
            args,
        )));
    }
    if name == "mutex" {
        let [initial, Expr::Name(invariant)] = args else {
            return Err("invalid arguments for mutex".into());
        };
        return unary(Unary::CreateMutex(invariant), initial, None);
    }
    if name == "release_mutex" {
        let [owner] = args else {
            return Err("invalid arguments for release_mutex".into());
        };
        return unary(Unary::ReleaseMutex, owner, None);
    }
    if name == "spawn" && builder.lookup_callable(&[name.to_owned()]).is_none() {
        return spawn_plan(builder, args).map(Some);
    }
    if name == "join" && builder.lookup_callable(&[name.to_owned()]).is_none() {
        let [argument] = args else {
            return Err("join requires one scoped task".into());
        };
        if !builder.signature.host_io {
            return Err(Error::new(Code::UndeclaredEffect, "join requires host_io"));
        }
        return unary(Unary::Join, argument, None);
    }
    if let Some(operation) = bit_operation(name) {
        let hint = expected.filter(|ty| integer(*ty));
        match args {
            [value] if name == "bitwise_not" => return unary(Unary::BitNot, value, hint),
            [left, right] if name != "bitwise_not" => {
                return Ok(Some(Plan::Binary(
                    BinaryOp::Bit {
                        op: operation,
                        name,
                    },
                    left,
                    right,
                    hint,
                    false,
                )));
            }
            _ => return Err(format!("incorrect number of operands for {name}").into()),
        }
    }
    let parameter_type = builder
        .type_parameters
        .get(name)
        .copied()
        .filter(|ty| integer(*ty));
    if let Some(target) = parameter_type.or_else(|| integer_type(name)) {
        let [argument] = args else {
            return Err(format!("{name} requires one argument").into());
        };
        return unary(
            Unary::Cast(target),
            argument,
            is_integer_literal(argument).then_some(target),
        );
    }
    if matches!(name, "write_byte" | "write_error_byte") {
        let [argument] = args else {
            return Err(format!("{name} requires one byte").into());
        };
        let (effect, authorized, callee) = if name == "write_byte" {
            ("write_stdout", builder.signature.stdout, Callee::WriteByte)
        } else {
            (
                "write_stderr",
                builder.signature.stderr,
                Callee::WriteErrorByte,
            )
        };
        if !authorized {
            return Err(Error::new(
                Code::UndeclaredEffect,
                format!("{name} requires a {effect} effect"),
            ));
        }
        return unary(Unary::Write(callee), argument, Some(Ty::Unsigned(8)));
    }
    Ok(None)
}

pub(super) fn complete_unary(
    builder: &mut Builder<'_, '_>,
    operation: Unary<'_>,
    value: ir::Expr,
) -> Check<TypedExpr> {
    Ok(match operation {
        Unary::Cast(target) => {
            let (input_min, input_max) = value.ty.integer_range().ok_or_else(|| {
                Error::new(
                    Code::TypeMismatch,
                    "integer conversion requires an integer value",
                )
            })?;
            let (target_min, target_max) = target.integer_range().unwrap();
            TypedExpr::new(
                target,
                ExprKind::Cast {
                    value: Box::new(value),
                    checked: (input_min < target_min || input_max > target_max)
                        && !builder.source_verified,
                },
            )
        }
        Unary::Convert {
            target,
            reinterpret,
            name,
        } => {
            if target.integer_bits().is_none() || value.ty.integer_bits().is_none() {
                return Err(Error::new(
                    Code::TypeMismatch,
                    format!("{name} requires integers"),
                ));
            }
            if reinterpret {
                if target.integer_bits() != value.ty.integer_bits() {
                    return Err("reinterpret_bits requires equal integer widths".into());
                }
                TypedExpr::new(target, ExprKind::Reinterpret(Box::new(value)))
            } else {
                let result = builder.types.checked_integer_result(target)?;
                TypedExpr::new(
                    result,
                    ExprKind::CheckedInteger {
                        op: CheckedOperation::Convert,
                        target,
                        args: vec![value],
                    },
                )
            }
        }
        Unary::Integer { op, checked, name } => {
            let left = ir::Expr::new(value.ty, ExprKind::Number(0));
            complete_binary(
                builder,
                BinaryOp::Integer { op, checked, name },
                left,
                value,
            )?
        }
        Unary::BitNot => {
            let width = value.ty.integer_bits().ok_or_else(|| {
                Error::new(
                    Code::TypeMismatch,
                    "bitwise_not requires an integer operand",
                )
            })?;
            let right = ir::Expr::new(value.ty, ExprKind::Number(u64::MAX >> (64 - width)));
            TypedExpr::new(
                value.ty,
                ExprKind::Binary {
                    op: Binary::BitXor,
                    left: Box::new(value),
                    right: Box::new(right),
                    checked: false,
                },
            )
        }
        Unary::FrameSuccess(ty) => TypedExpr::new(ty, ExprKind::ResultSuccess(Box::new(value))),
        Unary::Write(callee) => TypedExpr::new(
            Ty::Unit,
            ExprKind::Call {
                callee,
                args: vec![value],
            },
        ),
        Unary::AllocateStorage(element) => {
            let (result, error) = builder.types.storage_allocation_result(element)?;
            TypedExpr::new(
                result,
                ExprKind::AllocateStorage {
                    element,
                    error,
                    capacity: Box::new(value),
                },
            )
        }
        Unary::InitializeStorage {
            local,
            element,
            return_on_full,
        } => {
            let result = if return_on_full {
                builder.types.result(Ty::Unit, element.ty())?
            } else {
                Ty::Bool
            };
            TypedExpr::new(
                result,
                ExprKind::InitializeStorage {
                    local,
                    element,
                    value: Box::new(value),
                    return_on_full,
                },
            )
        }
        Unary::ReleaseStorage {
            return_on_nonempty,
            name,
        } => {
            let Ty::Storage { element } = value.ty else {
                return Err(format!("{name} requires a storage owner").into());
            };
            if !return_on_nonempty && element.owned() {
                return Err("release_storage requires copyable elements; drain the live owners and use release_empty_storage".into());
            }
            let result = if return_on_nonempty {
                builder.types.option(value.ty)?
            } else {
                Ty::Unit
            };
            TypedExpr::new(
                result,
                ExprKind::ReleaseStorage {
                    owner: Box::new(value),
                    return_on_nonempty,
                },
            )
        }
        Unary::AllocateChannel {
            element,
            pair,
            error,
            result,
        } => TypedExpr::new(
            result,
            ExprKind::Channel(ChannelOperation::Allocate {
                element,
                pair,
                error,
                capacity: Box::new(value),
            }),
        ),
        Unary::Send { sender, element } => {
            let result = builder.types.channel_type("SendResult", element)?;
            TypedExpr::new(
                result,
                ExprKind::Channel(ChannelOperation::Send {
                    sender,
                    element,
                    value: Box::new(value),
                }),
            )
        }
        Unary::CloseChannel(name) => {
            let Ty::ChannelEndpoint { element, end } = value.ty else {
                return Err(format!("{name} requires a channel endpoint").into());
            };
            match (name, end) {
                ("close_sender", ChannelEnd::Sender) => TypedExpr::new(
                    Ty::Unit,
                    ExprKind::Channel(ChannelOperation::CloseSender(Box::new(value))),
                ),
                ("try_close_receiver", ChannelEnd::Receiver) if builder.signature.host_io => {
                    let result = builder.types.channel_type("ReceiverCloseResult", element)?;
                    TypedExpr::new(
                        result,
                        ExprKind::Channel(ChannelOperation::CloseReceiver(Box::new(value))),
                    )
                }
                _ => {
                    return Err(format!(
                        "{name} requires the corresponding endpoint and its declared effects"
                    )
                    .into());
                }
            }
        }
        Unary::CreateMutex(invariant) => {
            let state = value.ty;
            let handle = builder.types.mutex_type(state)?;
            let invariant = builder.mutex_callback(invariant, state, false)?;
            let error = builder.types.mutex_error();
            let result = builder.types.result(handle, error)?;
            let operation = MutexOperation::Create { handle, invariant };
            if operation.host_io() && !builder.signature.host_io {
                return Err(Error::new(Code::UndeclaredEffect, "mutex requires host_io"));
            }
            TypedExpr::new(
                result,
                ExprKind::Call {
                    callee: Callee::Mutex(operation),
                    args: vec![value],
                },
            )
        }
        Unary::ReleaseMutex => {
            if builder.types.mutex_state(value.ty).is_none() {
                return Err("release_mutex requires a mutex handle".into());
            }
            let operation = MutexOperation::Release { handle: value.ty };
            if operation.host_io() && !builder.signature.host_io {
                return Err(Error::new(
                    Code::UndeclaredEffect,
                    "release_mutex requires host_io",
                ));
            }
            TypedExpr::new(
                Ty::Unit,
                ExprKind::Call {
                    callee: Callee::Mutex(operation),
                    args: vec![value],
                },
            )
        }
        Unary::Spawn {
            worker,
            kind,
            output,
        } => {
            let task = builder.types.scoped_task(output);
            let ty = builder.types.result(task, kind)?;
            builder.calls.insert(worker);
            TypedExpr::new(
                ty,
                ExprKind::Call {
                    callee: Callee::Spawn { worker, task },
                    args: vec![value],
                },
            )
        }
        Unary::Join => {
            let result = builder
                .types
                .task_result(value.ty)
                .ok_or("join requires a scoped task")?;
            TypedExpr::new(
                result,
                ExprKind::Call {
                    callee: Callee::Join {
                        task: value.ty,
                        result,
                    },
                    args: vec![value],
                },
            )
        }
    })
}

pub(super) fn complete_binary(
    builder: &mut Builder<'_, '_>,
    operation: BinaryOp<'_>,
    left: ir::Expr,
    right: ir::Expr,
) -> Check<TypedExpr> {
    Ok(match operation {
        BinaryOp::Integer { op, checked, name } => {
            let target = left.ty;
            if !integer(target) {
                return Err(Error::new(
                    Code::TypeMismatch,
                    format!("{name} requires integer operands"),
                ));
            }
            if checked {
                let result = builder.types.checked_integer_result(target)?;
                TypedExpr::new(
                    result,
                    ExprKind::CheckedInteger {
                        op: CheckedOperation::Binary(op),
                        target,
                        args: vec![left, right],
                    },
                )
            } else {
                TypedExpr::new(
                    target,
                    ExprKind::WrappingInteger {
                        op,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                )
            }
        }
        BinaryOp::Bit { op, name } => {
            left.ty
                .integer_bits()
                .ok_or_else(|| format!("{name} requires an integer operand"))?;
            TypedExpr::new(
                left.ty,
                ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                    checked: op.shifts(),
                },
            )
        }
    })
}

fn spawn_plan<'a>(builder: &mut Builder<'a, '_>, args: &'a [Expr]) -> Check<Plan<'a>> {
    const BAD_WORKER: &str =
        "spawn requires a terminating function taking one transferable input without preconditions";
    let [Expr::Name(name), input] = args else {
        return Err(BAD_WORKER.into());
    };
    if !builder.signature.host_io {
        return Err(Error::new(Code::UndeclaredEffect, "spawn requires host_io"));
    }
    let Some(worker) = builder
        .ordinary
        .get(name.as_str())
        .copied()
        .and_then(Callable::concrete)
    else {
        return Err(BAD_WORKER.into());
    };
    let definition = &builder.registry.definitions[worker];
    let signature = &definition.signature;
    let kind = match signature.args.as_slice() {
        [kind] => *kind,
        [kind, token] if Some(*token) == builder.types.cancellation_token => *kind,
        _ => return Err(BAD_WORKER.into()),
    };
    let output = signature.result;
    if Some(worker) == builder.entry
        || signature.stdin
        || signature.stdout
        || signature.stderr
        || signature.host_io
        || signature.has_requirements
        || !definition.interface.terminates
        || kind.words() > 7
        || output.words() > ir::CALL_WORD_LIMIT
        || !builder.types.task_transferable(kind)
        || !builder.types.task_transferable(output)
    {
        return Err(BAD_WORKER.into());
    }
    Ok(Plan::Unary(
        Unary::Spawn {
            worker,
            kind,
            output,
        },
        input,
        Some(kind),
    ))
}

fn parallel_plan<'a>(builder: &mut Builder<'a, '_>, args: &'a [Expr]) -> Check<Plan<'a>> {
    const BAD_WORKER: &str = "parallel_each requires a named terminating worker with a mutable slice and an optional shared slice";
    let Some((Expr::Name(worker), views)) = args.split_first() else {
        return Err(BAD_WORKER.into());
    };
    let Some(target) = builder
        .ordinary
        .get(worker.as_str())
        .copied()
        .and_then(Callable::concrete)
    else {
        return Err(BAD_WORKER.into());
    };
    let definition = &builder.registry.definitions[target];
    let signature = &definition.signature;
    let (view, shared) = match signature.args.as_slice() {
        [view @ Ty::Slice { mutable: true, .. }] => (*view, None),
        [
            view @ Ty::Slice { mutable: true, .. },
            table @ Ty::Slice { mutable: false, .. },
        ] => (*view, Some(*table)),
        _ => return Err(BAD_WORKER.into()),
    };
    if Some(target) == builder.entry
        || signature.result != Ty::Unit
        || signature.stdin
        || signature.stdout
        || signature.stderr
        || signature.host_io
        || signature.has_requirements
        || !definition.interface.terminates
    {
        return Err(BAD_WORKER.into());
    }
    let mut args = vec![view; 2];
    let mut access = vec![signature.access[0]; 2];
    if let Some(table) = shared {
        args.push(table);
        access.push(signature.access[1]);
    }
    let signature = Signature {
        args,
        result: Ty::Bool,
        access,
        stdin: false,
        stdout: false,
        preserves_stdout: false,
        stderr: false,
        host_io: true,
        has_requirements: false,
        borrowed_result: None,
    };
    builder.calls.insert(target);
    if signature.args.len() != views.len() {
        return Err(format!("parallel_each expects {} arguments", signature.args.len()).into());
    }
    // The original adapter checks the enclosing host effect before operands.
    if !builder.signature.host_io {
        return Err(Error::new(
            Code::UndeclaredEffect,
            "parallel_each requires host I/O effects that the caller lacks",
        ));
    }
    Ok(Plan::Call(Callee::ParallelEach(target), signature, views))
}

fn early_builtin(name: &str) -> bool {
    integer_intrinsic(name).is_some()
        || matches!(
            name,
            "channel"
                | "try_send"
                | "try_receive"
                | "close_sender"
                | "request_receiver_close"
                | "try_close_receiver"
                | "allocate"
                | "initialize_next"
                | "try_initialize_next"
                | "pop_initialized"
                | "transfer_initialized"
                | "release_storage"
                | "release_empty_storage"
                | "reinterpret_bits"
                | "checked_convert"
                | "parallel_each"
                | "request_cancellation"
                | "cancellation_requested"
                | "mutex"
                | "share_mutex"
                | "try_update_mutex"
                | "snapshot_mutex"
                | "release_mutex"
        )
}
