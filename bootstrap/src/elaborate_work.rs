// Copyright Bret Taylor

//! Source elaboration uses explicit continuations: neither expression depth
//! nor lexical block depth consumes native call frames. Scopes are persistent
//! values, and cleanup checkpoints follow the same depth-first traversal as
//! the executable source.

use super::*;

#[path = "elaborate_calls.rs"]
mod calls;

struct BlockFrame<'a> {
    source: &'a Block,
    scope: Scope<'a>,
    expected: Option<Ty>,
    statements: Vec<Stmt>,
    returns: bool,
    cleanup_start: usize,
}

struct ArrayFrame<'a> {
    source: &'a [Expr],
    scope: Scope<'a>,
    ty: Ty,
    element: Ty,
    values: Vec<ir::Expr>,
}

struct RecordFrame<'a> {
    source: &'a [(String, Expr)],
    scope: Scope<'a>,
    ty: Ty,
    layout: BTreeMap<&'a str, Field>,
    seen: BTreeSet<&'a str>,
    values: Vec<(usize, ir::Expr)>,
}

struct PackFrame<'a> {
    source: &'a [Expr],
    scope: Scope<'a>,
    ty: Ty,
    tag: Tag<'a>,
    values: Vec<(usize, ir::Expr)>,
}

struct CallFrame<'a> {
    source: &'a [Expr],
    scope: Scope<'a>,
    callee: Callee,
    signature: Signature,
    span: Option<&'a std::sync::Arc<crate::diagnostic::SourceSpan>>,
    values: Vec<ir::Expr>,
}

struct MatchFrame<'a> {
    source: &'a [(Pattern, Block)],
    scope: Scope<'a>,
    expected: Option<Ty>,
    value: ir::Expr,
    tags: Vec<Tag<'a>>,
    seen: BTreeSet<u64>,
    arms: Vec<ir::TagArm>,
    flow: Option<Ty>,
}

enum StatementEnd {
    Binding {
        mutable: bool,
    },
    SetLocal(usize),
    SetField {
        local: usize,
        offset: usize,
        borrowed: bool,
    },
    Expr,
    Return,
}

enum Value {
    Expr(TypedExpr),
    Block(TypedBlock),
}

enum Task<'a> {
    Expr(&'a Expr, Scope<'a>, Option<Ty>),
    Check(Option<Ty>),
    ErasedCall(ir::ErasedCallBindings, &'a [String]),
    Block(&'a Block, Scope<'a>, Option<Ty>),
    BlockNext(BlockFrame<'a>, usize),
    BlockEnd(BlockFrame<'a>, bool),
    StatementEnd(BlockFrame<'a>, usize, StatementEnd),
    StoreBase(BlockFrame<'a>, usize, &'a Expr, &'a Expr),
    StoreIndex(BlockFrame<'a>, usize, ir::Expr, &'a Expr),
    StoreValue(BlockFrame<'a>, usize, ir::Expr, ir::Expr),
    WhileCondition(BlockFrame<'a>, usize, &'a Block, crate::proof::LoopProof),
    WhileBody(BlockFrame<'a>, usize, ir::Expr, crate::proof::LoopProof),
    Negate,
    Repeat(Ty),
    Length,
    Project(&'a str),
    Sequence(&'a Expr, Scope<'a>, bool),
    SequenceEnd(bool),
    IndexBase(&'a Expr, Scope<'a>),
    IndexEnd(ir::Expr, Ty),
    Borrow(&'a Expr, Scope<'a>, Option<Ty>, bool),
    BorrowBase(&'a Expr, &'a Expr, Scope<'a>),
    BorrowStart(ir::Expr, &'a Expr, Scope<'a>),
    BorrowEnd(ir::Expr, ir::Expr),
    BinaryFirst(Binary, &'a Expr, Scope<'a>, bool, Option<(u32, u32)>),
    BinaryEnd(Binary, ir::Expr, bool, Option<(u32, u32)>),
    IfCondition(&'a Block, Option<&'a Block>, Scope<'a>, Option<Ty>),
    IfThen(ir::Expr, Option<&'a Block>, Scope<'a>, Option<Ty>),
    IfElse(ir::Expr, TypedBlock, Option<Ty>),
    ArrayNext(ArrayFrame<'a>),
    ArrayValue(ArrayFrame<'a>),
    RecordNext(RecordFrame<'a>),
    RecordValue(RecordFrame<'a>, usize),
    PackNext(PackFrame<'a>),
    PackValue(PackFrame<'a>, usize),
    CallNext(CallFrame<'a>),
    CallValue(CallFrame<'a>),
    BuiltinUnary(calls::Unary<'a>),
    BuiltinBinaryFirst(calls::BinaryOp<'a>, &'a Expr, Scope<'a>, bool),
    BuiltinBinaryEnd(calls::BinaryOp<'a>, ir::Expr, bool),
    BorrowLiteral(bool),
    Try(Option<Arc<SourceSpan>>),
    MatchValue(&'a [(Pattern, Block)], Scope<'a>, Option<Ty>),
    MatchNext(MatchFrame<'a>),
    MatchArm(MatchFrame<'a>, u64, Vec<(usize, usize)>),
    ResultSuccess(ir::Expr, usize, &'a Block, Scope<'a>, Option<Ty>),
    ResultError(ir::Expr, usize, TypedBlock, Option<Ty>),
}

fn expression(values: &mut Vec<Value>) -> Check<TypedExpr> {
    match values.pop() {
        Some(Value::Expr(value)) => Ok(value),
        _ => Err("invalid expression elaboration continuation".into()),
    }
}

fn block(values: &mut Vec<Value>) -> Check<TypedBlock> {
    match values.pop() {
        Some(Value::Block(value)) => Ok(value),
        _ => Err("invalid block elaboration continuation".into()),
    }
}

pub(super) fn lower_block<'a>(
    builder: &mut Builder<'a, '_>,
    source: &'a Block,
    scope: &Scope<'a>,
    expected: Option<Ty>,
) -> Check<TypedBlock> {
    let mut values = run(builder, Task::Block(source, scope.clone(), expected))?;
    block(&mut values)
}

fn run<'a>(builder: &mut Builder<'a, '_>, initial: Task<'a>) -> Check<Vec<Value>> {
    let mut tasks = vec![initial];
    let mut values = Vec::new();
    while let Some(task) = tasks.pop() {
        tasks
            .try_reserve(4)
            .map_err(|_| "could not grow elaboration continuations")?;
        values
            .try_reserve(2)
            .map_err(|_| "could not grow elaboration values")?;
        match task {
            Task::Check(expected) => {
                let value = expression(&mut values)?;
                if !value.returns {
                    require_type(value.expr.ty, expected)?;
                }
                values.push(Value::Expr(value));
            }
            Task::Expr(source, scope, expected) => {
                tasks.push(Task::Check(expected));
                match source {
                    Expr::Binary(op, left, right, span) => {
                        let op = binary_operator(*op);
                        let boolean = matches!(op, Binary::And | Binary::Or);
                        let arithmetic = arithmetic(op);
                        let hint = if boolean {
                            Some(Ty::Bool)
                        } else {
                            expected.filter(|ty| arithmetic && integer(*ty))
                        };
                        let right_first = !boolean
                            && is_integer_literal(left)
                            && (!is_integer_literal(right)
                                || matches!(left.as_ref(), Expr::Number(_))
                                    && matches!(right.as_ref(), Expr::Negate(_)));
                        let (first, second) = if right_first {
                            (right, left)
                        } else {
                            (left, right)
                        };
                        tasks.push(Task::BinaryFirst(
                            op,
                            second,
                            scope.clone(),
                            right_first,
                            *span,
                        ));
                        tasks.push(Task::Expr(first, scope, hint));
                    }
                    Expr::Negate(value) if !matches!(value.as_ref(), Expr::Number(_)) => {
                        tasks.push(Task::Negate);
                        tasks.push(Task::Expr(value, scope, expected));
                    }
                    Expr::Array(source) => {
                        let ty = array_type(source.len(), expected)?;
                        let element = ty.sequence_element().expect("array has elements").ty();
                        tasks.push(Task::ArrayNext(ArrayFrame {
                            source,
                            scope,
                            ty,
                            element,
                            values: Vec::new(),
                        }));
                    }
                    Expr::Repeat { value, count } => {
                        let ty = array_type(*count, expected)?;
                        let element = ty.sequence_element().expect("array has elements").ty();
                        tasks.push(Task::Repeat(ty));
                        tasks.push(Task::Expr(value, scope, Some(element)));
                    }
                    Expr::RepeatNamed { value, count } => {
                        let count = builder.types.constant_length(count)?;
                        let ty = array_type(count, expected)?;
                        let element = ty.sequence_element().expect("array has elements").ty();
                        tasks.push(Task::Repeat(ty));
                        tasks.push(Task::Expr(value, scope, Some(element)));
                    }
                    Expr::Borrow(place) | Expr::BorrowMutable(place) => {
                        tasks.push(Task::Borrow(
                            place,
                            scope,
                            expected,
                            matches!(source, Expr::BorrowMutable(_)),
                        ));
                    }
                    Expr::Index(base, index) => {
                        tasks.push(Task::IndexBase(index, scope.clone()));
                        tasks.push(Task::Sequence(base, scope, false));
                    }
                    Expr::Length(value)
                        if storage_local(value, &scope).is_none()
                            && !builder.owned_projection(value, &scope) =>
                    {
                        tasks.push(Task::Length);
                        if matches!(value.as_ref(), Expr::Name(name) if scope.get(name).is_some_and(|local| local.ty == Ty::ByteRegion))
                        {
                            tasks.push(Task::Borrow(value, scope, None, false));
                        } else if let Some(view) = builder.projected_array(value, &scope, false)? {
                            values.push(Value::Expr(TypedExpr {
                                expr: view,
                                returns: false,
                            }));
                        } else {
                            tasks.push(Task::Expr(value, scope, None));
                        }
                    }
                    Expr::Field(base, name)
                        if !builder.owned_projection(base, &scope)
                            && !(name == "capacity" && storage_local(base, &scope).is_some())
                            && !matches!(base.as_ref(), Expr::Name(name) if !scope.contains_key(name)) =>
                    {
                        tasks.push(Task::Project(name));
                        tasks.push(Task::Expr(base, scope, None));
                    }
                    Expr::If {
                        condition,
                        then_block,
                        else_block,
                    } => {
                        tasks.push(Task::IfCondition(
                            then_block,
                            else_block.as_ref(),
                            scope.clone(),
                            expected,
                        ));
                        tasks.push(Task::Expr(condition, scope, Some(Ty::Bool)));
                    }
                    Expr::Record {
                        qualifier,
                        name,
                        fields,
                    } => {
                        let ty = builder.types.literal_record(
                            qualifier.as_deref(),
                            name,
                            builder.aliases,
                            expected,
                        )?;
                        let layout = builder.types.record(ty)?.clone();
                        tasks.push(Task::RecordNext(RecordFrame {
                            source: fields,
                            scope,
                            ty,
                            layout,
                            seen: BTreeSet::new(),
                            values: Vec::new(),
                        }));
                    }
                    Expr::Try(operand, span) => {
                        let (_, error) = builder.types.result_payloads(builder.signature.result)
                            .ok_or("try requires a Result with the same error type as this function's result")?;
                        let hint = expected.and_then(|ty| builder.types.result(ty, error).ok());
                        tasks.push(Task::Try(span.clone()));
                        tasks.push(Task::Expr(operand, scope, hint));
                    }
                    Expr::Match { value, arms } => {
                        tasks.push(Task::MatchValue(arms, scope.clone(), expected));
                        tasks.push(Task::Expr(value, scope, None));
                    }
                    Expr::Call {
                        path,
                        type_arguments,
                        args,
                        ..
                    } if path == &["with_erased"] && type_arguments.is_empty() => {
                        let [
                            call @ Expr::Call {
                                path: callee_path, ..
                            },
                            mappings @ ..,
                        ] = args.as_slice()
                        else {
                            return Err("with_erased requires a direct ordinary call".into());
                        };
                        let mut bindings = ir::ErasedCallBindings::default();
                        for mapping in mappings {
                            let Expr::Call {
                                path,
                                type_arguments,
                                args,
                                ..
                            } = mapping
                            else {
                                return Err(
                                    "with_erased requires named input or result bindings".into()
                                );
                            };
                            let [name] = args.as_slice() else {
                                return Err("an erased call binding needs exactly one name".into());
                            };
                            let field = if path == &["erased_in"] {
                                &mut bindings.argument
                            } else if path == &["erased_out"] {
                                &mut bindings.result
                            } else {
                                return Err("expected erased_in or erased_out".into());
                            };
                            if field.is_some() || !type_arguments.is_empty() {
                                return Err("duplicate or generic erased call binding".into());
                            }
                            *field = Some(builder.capture_slot(name)?);
                        }
                        if bindings.argument.is_none() && bindings.result.is_none() {
                            return Err("with_erased requires at least one binding".into());
                        }
                        builder.has_proof = true;
                        tasks.push(Task::ErasedCall(bindings, callee_path));
                        tasks.push(Task::Expr(call, scope, expected));
                    }
                    Expr::Call {
                        path,
                        type_arguments,
                        args,
                        span,
                    } => {
                        if let Some(plan) =
                            calls::prepare(builder, path, type_arguments, args, &scope, expected)?
                        {
                            match plan {
                                calls::Plan::Call(callee, signature, operands) => {
                                    tasks.push(Task::CallNext(CallFrame {
                                        source: operands,
                                        scope,
                                        callee,
                                        signature,
                                        span: span.as_ref(),
                                        values: Vec::new(),
                                    }));
                                }
                                calls::Plan::Pack(ty, tag) => {
                                    tasks.push(Task::PackNext(PackFrame {
                                        source: args,
                                        scope,
                                        ty,
                                        tag,
                                        values: Vec::new(),
                                    }));
                                }
                                calls::Plan::Unary(kind, source, hint) => {
                                    tasks.push(Task::BuiltinUnary(kind));
                                    tasks.push(Task::Expr(source, scope, hint));
                                }
                                calls::Plan::Binary(kind, first, second, hint, right_first) => {
                                    tasks.push(Task::BuiltinBinaryFirst(
                                        kind,
                                        second,
                                        scope.clone(),
                                        right_first,
                                    ));
                                    tasks.push(Task::Expr(first, scope, hint));
                                }
                            }
                        } else {
                            values.push(Value::Expr(builder.atomic_call(
                                path,
                                type_arguments,
                                args,
                                &scope,
                                expected,
                            )?));
                        }
                    }
                    _ => values.push(Value::Expr(
                        builder.expression_leaf(source, &scope, expected)?,
                    )),
                }
            }
            Task::Negate => {
                let value = expression(&mut values)?.value()?;
                if !matches!(value.ty, Ty::Signed(_)) {
                    return Err("negation requires a signed integer".into());
                }
                values.push(Value::Expr(TypedExpr::new(
                    value.ty,
                    ExprKind::Binary {
                        op: Binary::Subtract,
                        left: Box::new(ir::Expr::new(value.ty, ExprKind::Number(0))),
                        right: Box::new(value),
                        checked: !builder.source_verified,
                    },
                )));
            }
            Task::Repeat(ty) => {
                let value = expression(&mut values)?.value()?;
                values.push(Value::Expr(TypedExpr::new(
                    ty,
                    ExprKind::RepeatArray(Box::new(value)),
                )));
            }
            Task::Length => {
                let value = expression(&mut values)?.value()?;
                let value = if value.ty.sequence_element().is_some() {
                    TypedExpr::new(Ty::Unsigned(64), ExprKind::Len(Box::new(value)))
                } else {
                    builder.project(value, "len")?
                };
                values.push(Value::Expr(value));
            }
            Task::Project(name) => {
                let value = expression(&mut values)?.value()?;
                values.push(Value::Expr(builder.project(value, name)?));
            }
            Task::BinaryFirst(op, second, scope, right_first, span) => {
                let first = expression(&mut values)?.value()?;
                let hint = Some(first.ty);
                tasks.push(Task::BinaryEnd(op, first, right_first, span));
                tasks.push(Task::Expr(second, scope, hint));
            }
            Task::BinaryEnd(op, first, right_first, span) => {
                let second = expression(&mut values)?.value()?;
                let (left, right) = if right_first {
                    (second, first)
                } else {
                    (first, second)
                };
                let boolean = matches!(op, Binary::And | Binary::Or);
                let arithmetic = arithmetic(op);
                if !boolean {
                    let equality = matches!(op, Binary::Equal | Binary::NotEqual);
                    if !integer(left.ty) && !(equality && builder.types.supports_equality(left.ty))
                    {
                        return Err(Error::new(
                            Code::TypeMismatch,
                            "operator requires integers, or equality of booleans or payload-free enums",
                        ));
                    }
                }
                let ty = if arithmetic { left.ty } else { Ty::Bool };
                let mut value = TypedExpr::new(
                    ty,
                    ExprKind::Binary {
                        op,
                        left: Box::new(left),
                        right: Box::new(right),
                        checked: arithmetic && !builder.source_verified,
                    },
                );
                value.expr.arithmetic_span = span;
                values.push(Value::Expr(value));
            }
            Task::Sequence(source, scope, write) => {
                tasks.push(Task::SequenceEnd(write));
                if let Some(view) = builder.projected_array(source, &scope, write)? {
                    values.push(Value::Expr(TypedExpr {
                        expr: view,
                        returns: false,
                    }));
                } else if matches!(source, Expr::Name(name) if matches!(lookup(&scope, name)?.ty, Ty::ByteRegion | Ty::Storage { .. }))
                {
                    tasks.push(Task::Borrow(source, scope, None, write));
                } else {
                    tasks.push(Task::Expr(source, scope, None));
                }
            }
            Task::SequenceEnd(write) => {
                let value = expression(&mut values)?.value()?;
                if write
                    && value.ty.borrow_mutability() != Some(true)
                    && !(matches!(value.ty, Ty::Array { .. })
                        && matches!(value.kind, ExprKind::Local(id) if builder.mutable_locals.contains(&id)))
                {
                    return Err("cannot write through an immutable sequence".into());
                }
                if let Some((local, _)) = borrows::origin(&value) {
                    builder.require_declared_access(local, write)?;
                }
                values.push(Value::Expr(TypedExpr {
                    expr: value,
                    returns: false,
                }));
            }
            Task::IndexBase(index, scope) => {
                let base = expression(&mut values)?.value()?;
                let element = base
                    .ty
                    .sequence_element()
                    .ok_or("index requires an array or slice")?
                    .ty();
                tasks.push(Task::IndexEnd(base, element));
                tasks.push(Task::Expr(index, scope, Some(Ty::Unsigned(64))));
            }
            Task::IndexEnd(base, element) => {
                let index = expression(&mut values)?.value()?;
                values.push(Value::Expr(TypedExpr::new(
                    element,
                    ExprKind::Index {
                        base: Box::new(base),
                        index: Box::new(index),
                        checked: !builder.source_verified,
                    },
                )));
            }
            Task::Borrow(place, scope, expected, mutable) => {
                if let Expr::SliceRange { base, start, end } = place {
                    tasks.push(Task::BorrowBase(start, end, scope.clone()));
                    tasks.push(Task::Borrow(base, scope, expected, mutable));
                } else if !mutable
                    && matches!(
                        place,
                        Expr::Array(_) | Expr::Repeat { .. } | Expr::RepeatNamed { .. }
                    )
                {
                    let array_type = match (expected, place) {
                        (Some(Ty::Slice { element, .. }), Expr::Array(values)) => Some(Ty::Array {
                            element,
                            len: values.len(),
                        }),
                        (Some(Ty::Slice { element, .. }), Expr::Repeat { count, .. }) => {
                            Some(Ty::Array {
                                element,
                                len: *count,
                            })
                        }
                        (Some(Ty::Slice { element, .. }), Expr::RepeatNamed { count, .. }) => {
                            Some(Ty::Array {
                                element,
                                len: builder.types.constant_length(count)?,
                            })
                        }
                        _ => None,
                    };
                    tasks.push(Task::BorrowLiteral(mutable));
                    tasks.push(Task::Expr(place, scope, array_type));
                } else {
                    values.push(Value::Expr(builder.borrow_leaf(place, &scope, mutable)?));
                }
            }
            Task::BorrowBase(start, end, scope) => {
                let base = expression(&mut values)?.value()?;
                if !matches!(base.ty, Ty::Slice { .. }) {
                    return Err("slice range requires an array or slice".into());
                }
                tasks.push(Task::BorrowStart(base, end, scope.clone()));
                tasks.push(Task::Expr(start, scope, Some(Ty::Unsigned(64))));
            }
            Task::BorrowStart(base, end, scope) => {
                let start = expression(&mut values)?.value()?;
                tasks.push(Task::BorrowEnd(base, start));
                tasks.push(Task::Expr(end, scope, Some(Ty::Unsigned(64))));
            }
            Task::BorrowEnd(base, start) => {
                let end = expression(&mut values)?.value()?;
                values.push(Value::Expr(TypedExpr::new(
                    base.ty,
                    ExprKind::Subslice {
                        base: Box::new(base),
                        start: Box::new(start),
                        end: Box::new(end),
                    },
                )));
            }
            Task::IfCondition(then_body, else_body, scope, expected) => {
                let condition = expression(&mut values)?.value()?;
                tasks.push(Task::IfThen(condition, else_body, scope.clone(), expected));
                tasks.push(Task::Block(then_body, scope, expected));
            }
            Task::IfThen(condition, else_body, scope, expected) => {
                let then_body = block(&mut values)?;
                if let Some(other) = else_body {
                    let hint = expected.or(then_body.value);
                    tasks.push(Task::IfElse(condition, then_body, expected));
                    tasks.push(Task::Block(other, scope, hint));
                } else {
                    let flow = join(then_body.value, Some(Ty::Unit))?;
                    values.push(Value::Expr(TypedExpr {
                        returns: flow.is_none(),
                        expr: ir::Expr::new(
                            flow.or(expected).unwrap_or(Ty::Unit),
                            ExprKind::If {
                                condition: Box::new(condition),
                                then_body: then_body.block,
                                else_body: None,
                            },
                        ),
                    }));
                }
            }
            Task::IfElse(condition, then_body, expected) => {
                let else_body = block(&mut values)?;
                let flow = join(then_body.value, else_body.value)?;
                values.push(Value::Expr(TypedExpr {
                    returns: flow.is_none(),
                    expr: ir::Expr::new(
                        flow.or(expected).unwrap_or(Ty::Unit),
                        ExprKind::If {
                            condition: Box::new(condition),
                            then_body: then_body.block,
                            else_body: Some(else_body.block),
                        },
                    ),
                }));
            }
            Task::ArrayNext(mut frame) => {
                if frame.values.len() == frame.source.len() {
                    values.push(Value::Expr(TypedExpr::new(
                        frame.ty,
                        ExprKind::Array(frame.values),
                    )));
                } else {
                    let next = &frame.source[frame.values.len()];
                    let scope = frame.scope.clone();
                    let expected = frame.element;
                    frame
                        .values
                        .try_reserve(1)
                        .map_err(|_| "could not grow array elaboration")?;
                    tasks.push(Task::ArrayValue(frame));
                    tasks.push(Task::Expr(next, scope, Some(expected)));
                }
            }
            Task::ArrayValue(mut frame) => {
                frame.values.push(expression(&mut values)?.value()?);
                tasks.push(Task::ArrayNext(frame));
            }
            Task::RecordNext(mut frame) => {
                if frame.values.len() == frame.source.len() {
                    if let Some(name) = frame.layout.keys().find(|name| !frame.seen.contains(*name))
                    {
                        return Err(format!("record literal is missing field {name}").into());
                    }
                    values.push(Value::Expr(TypedExpr::new(
                        frame.ty,
                        ExprKind::Pack {
                            tag: None,
                            fields: frame.values,
                        },
                    )));
                } else {
                    let (name, source) = &frame.source[frame.values.len()];
                    let field = frame
                        .layout
                        .get(name.as_str())
                        .ok_or_else(|| format!("record has no field {name}"))?;
                    if !frame.seen.insert(name) {
                        return Err(format!("record field {name} is initialized twice").into());
                    }
                    let offset = field.offset;
                    let ty = field.ty;
                    let scope = frame.scope.clone();
                    frame
                        .values
                        .try_reserve(1)
                        .map_err(|_| "could not grow record elaboration")?;
                    tasks.push(Task::RecordValue(frame, offset));
                    tasks.push(Task::Expr(source, scope, Some(ty)));
                }
            }
            Task::RecordValue(mut frame, offset) => {
                frame
                    .values
                    .push((offset, expression(&mut values)?.value()?));
                tasks.push(Task::RecordNext(frame));
            }
            Task::PackNext(mut frame) => {
                if frame.tag.fields.len() != frame.source.len() {
                    return Err(format!(
                        "variant {} expects {} arguments",
                        frame.tag.name,
                        frame.tag.fields.len()
                    )
                    .into());
                }
                if frame.values.len() == frame.source.len() {
                    values.push(Value::Expr(TypedExpr::new(
                        frame.ty,
                        ExprKind::Pack {
                            tag: Some(frame.tag.index),
                            fields: frame.values,
                        },
                    )));
                } else {
                    let index = frame.values.len();
                    let field = frame.tag.fields[index];
                    let source = &frame.source[index];
                    let scope = frame.scope.clone();
                    frame
                        .values
                        .try_reserve(1)
                        .map_err(|_| "could not grow variant elaboration")?;
                    tasks.push(Task::PackValue(frame, field.offset));
                    tasks.push(Task::Expr(source, scope, Some(field.ty)));
                }
            }
            Task::PackValue(mut frame, offset) => {
                frame
                    .values
                    .push((offset, expression(&mut values)?.value()?));
                tasks.push(Task::PackNext(frame));
            }
            Task::ErasedCall(bindings, path) => {
                let mut call = expression(&mut values)?;
                if !matches!(
                    call.expr.kind,
                    ExprKind::Call {
                        callee: Callee::Function(_),
                        ..
                    }
                ) || call.expr.erased_call.is_some()
                {
                    return Err(
                        "with_erased requires a direct call to a checked source function".into(),
                    );
                }
                call.expr.erased_call = Some(bindings);
                if let Some(steps) = builder.caller_steps {
                    steps.erased_call(path, bindings);
                }
                values.push(Value::Expr(call));
            }
            Task::CallNext(mut frame) => {
                if frame.values.len() == frame.source.len() {
                    borrows::check_call(&frame.values)
                        .map_err(|message| Error::new(Code::LoanConflict, message))?;
                    let mut call = TypedExpr::new(
                        frame.signature.result,
                        ExprKind::Call {
                            callee: frame.callee,
                            args: frame.values,
                        },
                    );
                    call.expr.borrowed_argument = frame.signature.borrowed_result;
                    if frame.signature.has_requirements
                        || matches!(frame.callee, Callee::ParallelEach(_))
                    {
                        call.expr.call_span = frame.span.cloned();
                    }
                    values.push(Value::Expr(call));
                } else {
                    let index = frame.values.len();
                    let source = &frame.source[index];
                    let ty = frame.signature.args[index];
                    let scope = frame.scope.clone();
                    frame
                        .values
                        .try_reserve(1)
                        .map_err(|_| "could not grow call elaboration")?;
                    tasks.push(Task::CallValue(frame));
                    tasks.push(Task::Expr(source, scope, Some(ty)));
                }
            }
            Task::CallValue(mut frame) => {
                let value = expression(&mut values)?.value()?;
                let index = frame.values.len();
                if frame.signature.args[index].borrow_mutability().is_some()
                    && let Some((local, _)) = borrows::origin(&value)
                {
                    let access = frame.signature.access[index];
                    if access.read {
                        builder.require_declared_access(local, false)?;
                    }
                    if access.write {
                        builder.require_declared_access(local, true)?;
                    }
                }
                frame.values.push(value);
                tasks.push(Task::CallNext(frame));
            }
            Task::BuiltinUnary(kind) => {
                let value = expression(&mut values)?.value()?;
                values.push(Value::Expr(calls::complete_unary(builder, kind, value)?));
            }
            Task::BuiltinBinaryFirst(kind, source, scope, right_first) => {
                let first = expression(&mut values)?.value()?;
                if let calls::BinaryOp::Bit { name, .. } = &kind {
                    first
                        .ty
                        .integer_bits()
                        .ok_or_else(|| format!("{name} requires an integer operand"))?;
                }
                let hint = calls::second_type(&kind, first.ty);
                tasks.push(Task::BuiltinBinaryEnd(kind, first, right_first));
                tasks.push(Task::Expr(source, scope, Some(hint)));
            }
            Task::BuiltinBinaryEnd(kind, first, right_first) => {
                let second = expression(&mut values)?.value()?;
                let (left, right) = if right_first {
                    (second, first)
                } else {
                    (first, second)
                };
                values.push(Value::Expr(calls::complete_binary(
                    builder, kind, left, right,
                )?));
            }
            Task::BorrowLiteral(mutable) => {
                let value = expression(&mut values)?.value()?;
                let element = value
                    .ty
                    .sequence_element()
                    .ok_or("slice borrow requires a sequence or byte region")?;
                values.push(Value::Expr(TypedExpr::new(
                    Ty::Slice { element, mutable },
                    ExprKind::Borrow(Box::new(value)),
                )));
            }
            Task::Try(span) => {
                let value = expression(&mut values)?.value()?;
                values.push(Value::Expr(builder.finish_try(value, span)?));
            }
            Task::MatchValue(arms, scope, expected) => {
                let value = expression(&mut values)?.value()?;
                if matches!(value.ty, Ty::FrameResult(_)) {
                    let (binder, success, error) = match arms {
                        [
                            (Pattern::Success(name), success),
                            (Pattern::Error(None), error),
                        ]
                        | [
                            (Pattern::Error(None), error),
                            (Pattern::Success(name), success),
                        ] => (name, success, error),
                        _ => {
                            return Err(
                                "expected one Success binding and one Error(_) match arm".into()
                            );
                        }
                    };
                    let mut success_scope = scope.clone();
                    let local =
                        builder.declare(&mut success_scope, binder, Ty::Unsigned(16), false)?;
                    tasks.push(Task::ResultSuccess(value, local.id, error, scope, expected));
                    tasks.push(Task::Block(success, success_scope, expected));
                } else {
                    let tags = builder.types.tags(value.ty)?.to_vec();
                    tasks.push(Task::MatchNext(MatchFrame {
                        source: arms,
                        scope,
                        expected,
                        value,
                        tags,
                        seen: BTreeSet::new(),
                        arms: Vec::new(),
                        flow: None,
                    }));
                }
            }
            Task::MatchNext(mut frame) => {
                if frame.arms.len() == frame.source.len() {
                    if let Some(tag) = frame
                        .tags
                        .iter()
                        .find(|tag| !frame.seen.contains(&tag.index))
                    {
                        return Err(format!("non-exhaustive match is missing {}", tag.name).into());
                    }
                    values.push(Value::Expr(TypedExpr {
                        returns: frame.flow.is_none(),
                        expr: ir::Expr::new(
                            frame.flow.or(frame.expected).unwrap_or(Ty::Unit),
                            ExprKind::MatchTag {
                                value: Box::new(frame.value),
                                arms: frame.arms,
                            },
                        ),
                    }));
                } else {
                    let (pattern, body) = &frame.source[frame.arms.len()];
                    let (name, bindings) = pattern.parts();
                    let tag = frame
                        .tags
                        .iter()
                        .find(|tag| tag.name == name)
                        .ok_or_else(|| {
                            format!("match variant {name} does not belong to this type")
                        })?;
                    if !frame.seen.insert(tag.index) {
                        return Err(format!("duplicate match arm for {name}").into());
                    }
                    if tag.fields.len() != bindings.len() {
                        return Err(format!(
                            "match variant {name} expects {} payload bindings",
                            tag.fields.len()
                        )
                        .into());
                    }
                    let tag_index = tag.index;
                    let mut scope = frame.scope.clone();
                    let mut locals = Vec::new();
                    for (binding, field) in bindings.into_iter().zip(&tag.fields) {
                        if let Some(binding) = binding {
                            let local = builder.declare(&mut scope, binding, field.ty, false)?;
                            locals.push((local.id, field.offset));
                        } else if builder.types.strict_owner(field.ty) {
                            return Err(format!(
                                "match variant {name} cannot discard an owned resource"
                            )
                            .into());
                        }
                    }
                    let expected = frame.expected.or(frame.flow);
                    frame
                        .arms
                        .try_reserve(1)
                        .map_err(|_| "could not grow match elaboration")?;
                    tasks.push(Task::MatchArm(frame, tag_index, locals));
                    tasks.push(Task::Block(body, scope, expected));
                }
            }
            Task::MatchArm(mut frame, tag, bindings) => {
                let body = block(&mut values)?;
                frame.flow = join(frame.flow, body.value)?;
                frame.arms.push(ir::TagArm {
                    tag,
                    bindings,
                    body: body.block,
                });
                tasks.push(Task::MatchNext(frame));
            }
            Task::ResultSuccess(value, local, error, scope, expected) => {
                let success = block(&mut values)?;
                let hint = expected.or(success.value);
                tasks.push(Task::ResultError(value, local, success, expected));
                tasks.push(Task::Block(error, scope, hint));
            }
            Task::ResultError(value, local, success, expected) => {
                let error = block(&mut values)?;
                let flow = join(success.value, error.value)?;
                values.push(Value::Expr(TypedExpr {
                    returns: flow.is_none(),
                    expr: ir::Expr::new(
                        flow.or(expected).unwrap_or(Ty::Unit),
                        ExprKind::MatchResult {
                            value: Box::new(value),
                            success: local,
                            success_body: success.block,
                            error_body: error.block,
                        },
                    ),
                }));
            }
            Task::Block(source, scope, expected) => {
                let cleanup_start = builder.cleanups.len();
                tasks.push(Task::BlockNext(
                    BlockFrame {
                        source,
                        scope,
                        expected,
                        statements: Vec::new(),
                        returns: false,
                        cleanup_start,
                    },
                    0,
                ));
            }
            Task::BlockNext(mut frame, index) => {
                frame
                    .statements
                    .try_reserve(builder.cleanups.len() + 4)
                    .map_err(|_| "could not grow block elaboration")?;
                if index == frame.source.statements.len() {
                    match (&frame.source.tail, frame.returns) {
                        (Some(_), true) => {
                            return Err(
                                "unreachable expression following an unconditional return".into()
                            );
                        }
                        (Some(tail), false) => {
                            let scope = frame.scope.clone();
                            let expected = frame.expected;
                            tasks.push(Task::BlockEnd(frame, true));
                            tasks.push(Task::Expr(tail, scope, expected));
                        }
                        (None, false) => {
                            require_type(Ty::Unit, frame.expected)?;
                            tasks.push(Task::BlockEnd(frame, false));
                        }
                        (None, true) => tasks.push(Task::BlockEnd(frame, false)),
                    }
                    continue;
                }
                if frame.returns {
                    return Err("unreachable statement following an unconditional return".into());
                }
                let statement = &frame.source.statements[index];
                match statement {
                    Statement::Let { ty, value, .. } | Statement::LetMutable { ty, value, .. } => {
                        let expected = ty
                            .as_ref()
                            .map(|ty| {
                                builder.types.ty_with_parameters(
                                    ty,
                                    builder.aliases,
                                    builder.type_parameters,
                                )
                            })
                            .transpose()?;
                        let scope = frame.scope.clone();
                        tasks.push(Task::StatementEnd(
                            frame,
                            index,
                            StatementEnd::Binding {
                                mutable: matches!(statement, Statement::LetMutable { .. }),
                            },
                        ));
                        tasks.push(Task::Expr(value, scope, expected));
                    }
                    Statement::Assign { target, value } => {
                        let base = if let Expr::Index(base, _) = target {
                            base
                        } else {
                            target
                        };
                        if !matches!(target, Expr::Index(_, _))
                            && let Some(local) =
                                projection_root(base).and_then(|name| frame.scope.get(name))
                        {
                            builder.check_pending_cleanup(local.id)?;
                        }
                        match target {
                            Expr::Name(name) => {
                                let local = lookup(&frame.scope, name)?;
                                if !local.mutable
                                    || matches!(local.ty, Ty::Array { .. })
                                    || local.ty.borrow_mutability().is_some()
                                {
                                    return Err(format!("{name} cannot be reassigned").into());
                                }
                                let scope = frame.scope.clone();
                                tasks.push(Task::StatementEnd(
                                    frame,
                                    index,
                                    StatementEnd::SetLocal(local.id),
                                ));
                                tasks.push(Task::Expr(value, scope, Some(local.ty)));
                            }
                            Expr::Index(base, subscript) => {
                                let scope = frame.scope.clone();
                                tasks.push(Task::StoreBase(frame, index, subscript, value));
                                tasks.push(Task::Sequence(base, scope, true));
                            }
                            Expr::Field(_, _) | Expr::Length(_) => {
                                let (local, field) = builder.record_place(target, &frame.scope)?;
                                if builder.types.owned(field.ty) {
                                    return Err("cannot reassign an owned field".into());
                                }
                                let borrowed = local.ty.record_pointee().is_some();
                                builder.require_record_mutability(local)?;
                                if borrowed {
                                    builder.require_declared_access(local.id, true)?;
                                }
                                let scope = frame.scope.clone();
                                tasks.push(Task::StatementEnd(
                                    frame,
                                    index,
                                    StatementEnd::SetField {
                                        local: local.id,
                                        offset: field.offset,
                                        borrowed,
                                    },
                                ));
                                tasks.push(Task::Expr(value, scope, Some(field.ty)));
                            }
                            _ => {
                                return Err(
                                    "assignment requires a mutable local, field, or index".into()
                                );
                            }
                        }
                    }
                    Statement::While {
                        condition,
                        invariants,
                        decreases,
                        body,
                        locations,
                    } => {
                        let proof = crate::proof::LoopProof {
                            invariants: invariants
                                .iter()
                                .map(|expr| {
                                    builder.proof_predicate(
                                        expr,
                                        &frame.scope,
                                        ProofClause::Invariant,
                                    )
                                })
                                .collect::<Check<_>>()?,
                            decreases: decreases
                                .as_ref()
                                .map(|expr| builder.proof_term(expr, &frame.scope))
                                .transpose()?,
                            locations: locations.clone(),
                        };
                        builder.has_proof |=
                            !proof.invariants.is_empty() || proof.decreases.is_some();
                        builder.uses_indexed_reads |= proof
                            .decreases
                            .as_ref()
                            .is_some_and(crate::proof::Term::contains_index);
                        builder.uses_record_reads |= proof
                            .decreases
                            .as_ref()
                            .is_some_and(crate::proof::Term::contains_record_index);
                        let scope = frame.scope.clone();
                        tasks.push(Task::WhileCondition(frame, index, body, proof));
                        tasks.push(Task::Expr(condition, scope, Some(Ty::Bool)));
                    }
                    Statement::Return(value, _) | Statement::Expr(value) => {
                        let returning = matches!(statement, Statement::Return(..));
                        let expected = returning.then_some(builder.signature.result);
                        let scope = frame.scope.clone();
                        tasks.push(Task::StatementEnd(
                            frame,
                            index,
                            if returning {
                                StatementEnd::Return
                            } else {
                                StatementEnd::Expr
                            },
                        ));
                        tasks.push(Task::Expr(value, scope, expected));
                    }
                    _ => {
                        frame.returns = builder.statement(
                            statement,
                            &mut frame.scope,
                            &mut frame.statements,
                        )?;
                        tasks.push(Task::BlockNext(frame, index + 1));
                    }
                }
            }
            Task::StatementEnd(mut frame, index, action) => {
                let typed = expression(&mut values)?;
                match action {
                    StatementEnd::Binding { mutable } => {
                        let input = typed.value()?;
                        match input.ty {
                            Ty::Unit | Ty::Slice { .. } | Ty::RecordRef { .. } => {
                                return Err("bind an owned value; borrows are temporary".into());
                            }
                            Ty::Array { .. }
                                if !matches!(
                                    input.kind,
                                    ExprKind::Array(_) | ExprKind::RepeatArray(_)
                                ) =>
                            {
                                return Err(
                                    "initialize an owned array with a literal or repetition".into(),
                                );
                            }
                            _ => {}
                        }
                        let (Statement::Let { name, .. } | Statement::LetMutable { name, .. }) =
                            &frame.source.statements[index]
                        else {
                            unreachable!()
                        };
                        let local = builder.declare(&mut frame.scope, name, input.ty, mutable)?;
                        frame.statements.push(Stmt::Set(local.id, input));
                    }
                    StatementEnd::SetLocal(local) => {
                        frame.statements.push(Stmt::Set(local, typed.value()?))
                    }
                    StatementEnd::SetField {
                        local,
                        offset,
                        borrowed,
                    } => {
                        let value = typed.value()?;
                        frame.statements.push(if borrowed {
                            Stmt::SetBorrowedField {
                                local,
                                offset,
                                value,
                            }
                        } else {
                            Stmt::SetField {
                                local,
                                offset,
                                value,
                            }
                        });
                    }
                    StatementEnd::Expr => {
                        if matches!(typed.expr.ty, Ty::Array { .. })
                            || typed.expr.ty.borrow_mutability().is_some()
                        {
                            return Err(
                                "array and borrow values require a storage or call context".into(),
                            );
                        }
                        frame.statements.push(Stmt::Eval(typed.expr));
                        frame.returns = typed.returns;
                    }
                    StatementEnd::Return => {
                        let Statement::Return(_, span) = &frame.source.statements[index] else {
                            unreachable!()
                        };
                        builder.emit_return(&mut frame.statements, typed.value()?, span.clone());
                        frame.returns = true;
                    }
                }
                tasks.push(Task::BlockNext(frame, index + 1));
            }
            Task::StoreBase(frame, index, subscript, source) => {
                let base = expression(&mut values)?.value()?;
                base.ty
                    .sequence_element()
                    .ok_or("index assignment requires a sequence")?;
                let scope = frame.scope.clone();
                tasks.push(Task::StoreIndex(frame, index, base, source));
                tasks.push(Task::Expr(subscript, scope, Some(Ty::Unsigned(64))));
            }
            Task::StoreIndex(frame, index, base, source) => {
                let subscript = expression(&mut values)?.value()?;
                let element = base.ty.sequence_element().expect("validated sequence").ty();
                let scope = frame.scope.clone();
                tasks.push(Task::StoreValue(frame, index, base, subscript));
                tasks.push(Task::Expr(source, scope, Some(element)));
            }
            Task::StoreValue(mut frame, index, base, subscript) => {
                let value = expression(&mut values)?.value()?;
                frame.statements.push(Stmt::Store {
                    base,
                    index: subscript,
                    value,
                });
                tasks.push(Task::BlockNext(frame, index + 1));
            }
            Task::WhileCondition(frame, index, body, proof) => {
                let condition = expression(&mut values)?.value()?;
                let scope = frame.scope.clone();
                tasks.push(Task::WhileBody(frame, index, condition, proof));
                tasks.push(Task::Block(body, scope, Some(Ty::Unit)));
            }
            Task::WhileBody(mut frame, index, condition, proof) => {
                let body = block(&mut values)?.block;
                frame.statements.push(Stmt::While {
                    condition,
                    body,
                    proof,
                });
                tasks.push(Task::BlockNext(frame, index + 1));
            }
            Task::BlockEnd(mut frame, has_tail) => {
                let tail = if has_tail {
                    let typed = expression(&mut values)?;
                    frame.returns = typed.returns;
                    Some(Box::new(typed.expr))
                } else {
                    None
                };
                let value =
                    (!frame.returns).then(|| tail.as_ref().map_or(Ty::Unit, |value| value.ty));
                let tail = if !frame.returns && builder.cleanups.len() > frame.cleanup_start {
                    let value = tail
                        .map_or_else(|| ir::Expr::new(Ty::Unit, ExprKind::Unit), |value| *value);
                    Some(Box::new(builder.cleanup_value(
                        &mut frame.statements,
                        value,
                        frame.cleanup_start,
                        false,
                    )))
                } else {
                    tail
                };
                builder.cleanups.truncate(frame.cleanup_start);
                values.push(Value::Block(TypedBlock {
                    block: ir::Block {
                        statements: frame.statements,
                        tail,
                    },
                    value,
                }));
            }
        }
    }
    if values.len() != 1 {
        return Err("unbalanced elaboration continuation results".into());
    }
    Ok(values)
}

fn arithmetic(op: Binary) -> bool {
    matches!(
        op,
        Binary::Add | Binary::Subtract | Binary::Multiply | Binary::Divide | Binary::Modulo
    )
}

fn binary_operator(op: Op) -> Binary {
    match op {
        Op::Add => Binary::Add,
        Op::Subtract => Binary::Subtract,
        Op::Multiply => Binary::Multiply,
        Op::Divide => Binary::Divide,
        Op::Modulo => Binary::Modulo,
        Op::Equal => Binary::Equal,
        Op::NotEqual => Binary::NotEqual,
        Op::Less => Binary::Less,
        Op::LessEqual => Binary::LessEqual,
        Op::Greater => Binary::Greater,
        Op::GreaterEqual => Binary::GreaterEqual,
        Op::And => Binary::And,
        Op::Or => Binary::Or,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_source;

    fn tail_block(value: Expr) -> Block {
        Block {
            statements: Vec::new(),
            tail: Some(Box::new(value)),
        }
    }

    #[test]
    fn contextual_constructors_keep_priority_over_scalar_and_bit_intrinsics() {
        let source = parse_source(
            "enum Value { UInt8(UInt8), bitwise_not(UInt8) } \
             function main() -> UInt8 { \
                 let first: Value = UInt8(5) \
                 let second: Value = bitwise_not(7) \
                 match first { UInt8(value) => value, bitwise_not(value) => value } \
             }",
        )
        .unwrap();
        elaborate(&source, &[], false).unwrap();
    }

    #[test]
    fn deep_invalid_operands_report_type_errors_without_native_recursion() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut source = parse_source("function main() -> UInt8 { 0 }").unwrap();
                let mut value = Expr::Bool(false);
                for _ in 0..5000 {
                    value = Expr::Call {
                        path: vec!["UInt8".into()],
                        type_arguments: vec![],
                        args: vec![value],
                        span: None,
                    };
                }
                source.functions[0].body = Some(tail_block(value));
                let error = elaborate(&source, &[], false).err().unwrap();
                assert!(
                    error
                        .to_string()
                        .contains("integer conversion requires an integer value"),
                    "{error}"
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn deeply_nested_executable_forms_use_continuations_on_a_small_stack() {
        std::thread::Builder::new().stack_size(256 * 1024).spawn(|| {
            for form in 0..5 {
                let mut source = parse_source("function identity(value: UInt8) -> UInt8 { value } function main() -> UInt8 { 0 }").unwrap();
                let mut value = Expr::Number(0);
                for index in 0..5000 {
                    value = match form {
                        0 => Expr::Binary(Op::Add, Box::new(value), Box::new(Expr::Number(0)), None),
                        1 => Expr::Binary(Op::Add, Box::new(Expr::Number(0)), Box::new(value), None),
                        2 => Expr::Call { path: vec!["identity".into()], type_arguments: vec![], args: vec![value], span: None },
                        3 => Expr::Call { path: vec!["UInt8".into()], type_arguments: vec![], args: vec![value], span: None },
                        _ => Expr::If {
                            condition: Box::new(Expr::Bool(true)),
                            then_block: Block {
                                statements: vec![Statement::Let { name: format!("local_{index}"), ty: Some(syntax::Type::UInt8), value: Expr::Number(0) }],
                                tail: Some(Box::new(value)),
                            },
                            else_block: Some(tail_block(Expr::Number(0))),
                        },
                    };
                }
                source.functions.iter_mut().find(|function| function.name == "main").unwrap().body = Some(tail_block(value));
                let program = elaborate(&source, &[], false).unwrap();
                assert_eq!(program.functions[program.executable_entry().unwrap()].body.tail.as_ref().unwrap().ty, Ty::Unsigned(8));
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    fn deep_subslice_borrows_and_record_places_do_not_recurse() {
        std::thread::Builder::new().stack_size(256 * 1024).spawn(|| {
            let mut source = parse_source("function inspect(bytes: &Slice<UInt8>) -> UInt8 effects { read(bytes) } { bytes[0] } function main() -> UInt8 { 0 }").unwrap();
            let mut place = Expr::Name("bytes".into());
            for _ in 0..5000 {
                place = Expr::SliceRange { base: Box::new(place), start: Box::new(Expr::Number(0)), end: Box::new(Expr::Number(1)) };
            }
            source.functions.iter_mut().find(|function| function.name == "inspect").unwrap().body = Some(tail_block(Expr::Index(Box::new(Expr::Borrow(Box::new(place))), Box::new(Expr::Number(0)))));
            elaborate(&source, &[], false).unwrap();

            let mut text = String::from("record R0 { value: UInt8 }\n");
            for index in 1..5000 { text.push_str(&format!("record R{index} {{ next: R{} }}\n", index - 1)); }
            text.push_str("function inspect(value: R4999) -> UInt8 { 0 } function main() -> UInt8 { 0 }");
            let mut source = parse_source(&text).unwrap();
            let mut place = Expr::Name("value".into());
            for _ in 1..5000 { place = Expr::Field(Box::new(place), "next".into()); }
            source.functions.iter_mut().find(|function| function.name == "inspect").unwrap().body = Some(tail_block(Expr::Field(Box::new(Expr::Borrow(Box::new(place))), "value".into())));
            elaborate(&source, &[], false).unwrap();
        }).unwrap().join().unwrap();
    }
}
