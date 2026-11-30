// Copyright Bret Taylor

//! Symbolic evaluation of the approved typed source.

use super::{
    Argument, Boundary, Budget, CallEvent, Cell, Check, Execution, Linear, MAX_CALL_DEPTH,
    MAX_REGION_BYTES, MAX_STEPS, Path, Relation, SliceWrites, Writes, bits, check_width, contract,
    disjoint_slice_views, equal, limit, load, modulus, multiply, number, restrict, store,
};
use crate::{
    ir::{Binary, Block, Callee, Element, Expr, ExprKind, Function, Stmt, TagArm, Ty},
    native_validate::{MAX_PATHS, wrapping_paths},
};

pub(super) fn execute(
    function: &Function,
    locals: Vec<Option<Value>>,
    path: Path,
    boundary: &mut Boundary,
    functions: &[Function],
) -> Check<Vec<Execution>> {
    execute_with_memory(
        function,
        locals,
        path,
        boundary,
        functions,
        None,
        &mut Budget(MAX_STEPS),
    )
}

pub(super) fn execute_with_memory(
    function: &Function,
    locals: Vec<Option<Value>>,
    path: Path,
    boundary: &mut Boundary,
    functions: &[Function],
    previous: Option<&Execution>,
    budget: &mut Budget,
) -> Check<Vec<Execution>> {
    // This evaluator belongs to the opt-in memory/model proof checker. Its
    // work budget cannot by itself protect recursive descent through a deep
    // executable tree, so diagnose the proof policy before evaluating it.
    crate::proof_budget::function_depth(&function.body)?;
    let mut run = SourceRun {
        boundary,
        functions,
        local_types: &function.locals,
        budget,
    };
    source_block(
        &function.body,
        Source {
            locals,
            path,
            writes: previous.map_or_else(Writes::new, |run| run.writes.clone()),
            slice_writes: previous.map_or_else(SliceWrites::new, |run| run.slice_writes.clone()),
            calls: Vec::new(),
            depth: 0,
        },
        &mut run,
    )?
    .into_iter()
    .map(|step| {
        let result = match step.flow {
            Flow::Value(value) | Flow::Return(value) => {
                let words = value.words()?;
                if words.len() != function.result.words() {
                    return Err("source return has the wrong native layout".into());
                }
                Some(words)
            }
            Flow::Trap => None,
        };
        Ok(Execution {
            path: step.state.path,
            result,
            writes: step.state.writes,
            slice_writes: step.state.slice_writes,
            calls: step.state.calls,
        })
    })
    .collect()
}

#[derive(Clone)]
pub(super) enum Value {
    Words(Vec<Linear>),
    View(View),
    Record,
}

#[derive(Clone)]
pub(super) struct View {
    pub(super) offset: Linear,
    pub(super) length: Linear,
    pub(super) mutable: bool,
    pub(super) read: bool,
    pub(super) write: bool,
}

impl Value {
    pub(super) fn number(value: Linear) -> Self {
        Self::Words(vec![value])
    }

    fn unit() -> Self {
        Self::Words(vec![])
    }

    fn words(self) -> Check<Vec<Linear>> {
        match self {
            Self::Words(words) => Ok(words),
            _ => Err("source borrow cannot escape the checked call boundary".into()),
        }
    }

    fn scalar(self) -> Check<Linear> {
        let mut words = self.words()?;
        if words.len() != 1 {
            return Err("source expression requires one scalar word".into());
        }
        Ok(words.pop().unwrap())
    }

    fn view(self) -> Check<View> {
        match self {
            Self::View(view) => Ok(view),
            _ => Err("source index requires an approved byte view".into()),
        }
    }
}

struct SourceRun<'a> {
    boundary: &'a mut Boundary,
    functions: &'a [Function],
    local_types: &'a [Ty],
    budget: &'a mut Budget,
}

#[derive(Clone)]
struct Source {
    locals: Vec<Option<Value>>,
    path: Path,
    writes: Writes,
    slice_writes: SliceWrites,
    calls: Vec<CallEvent>,
    depth: usize,
}

enum Flow {
    Value(Value),
    Return(Value),
    Trap,
}

struct Step {
    state: Source,
    flow: Flow,
}

fn value(state: Source, value: Value) -> Vec<Step> {
    vec![Step {
        state,
        flow: Flow::Value(value),
    }]
}

fn then(
    steps: Vec<Step>,
    mut next: impl FnMut(Source, Value) -> Check<Vec<Step>>,
) -> Check<Vec<Step>> {
    let mut result = Vec::new();
    for step in steps {
        match step.flow {
            Flow::Value(value) => result.extend(next(step.state, value)?),
            Flow::Return(_) | Flow::Trap => result.push(step),
        }
        limit(&result)?;
    }
    Ok(result)
}

fn source_block(block: &Block, state: Source, run: &mut SourceRun<'_>) -> Check<Vec<Step>> {
    let mut steps = value(state, Value::unit());
    for statement in &block.statements {
        run.budget.step()?;
        steps = then(steps, |state, _| {
            let expr = match statement {
                Stmt::Set(_, expr)
                | Stmt::SetBorrowedField { value: expr, .. }
                | Stmt::Eval(expr)
                | Stmt::Return(expr) => expr,
                Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_) => {
                    return Ok(value(state, Value::unit()));
                }
                Stmt::Store {
                    base,
                    index,
                    value: element,
                } => {
                    return source_store(state, base, index, element, run);
                }
                Stmt::While {
                    condition, body, ..
                } if run.boundary.symbolic_bytes() => {
                    return source_while(state, condition, body, run);
                }
                _ => return Err("unsupported source statement in native memory validation".into()),
            };
            let values = source_expr(expr, state, run)?;
            then(values, |mut state, evaluated| {
                match statement {
                    Stmt::Set(id, _) => {
                        *state.locals.get_mut(*id).ok_or("unknown source local")? = Some(evaluated);
                    }
                    Stmt::SetBorrowedField { local, offset, .. } => {
                        let offset = field(&state, run.boundary, *local, *offset, expr.ty)?;
                        store(
                            run.boundary,
                            &state.path,
                            &mut state.writes,
                            offset,
                            8,
                            evaluated.scalar()?,
                        )?;
                    }
                    Stmt::Return(_) => {
                        return Ok(vec![Step {
                            state,
                            flow: Flow::Return(evaluated),
                        }]);
                    }
                    _ => {}
                }
                Ok(value(state, Value::unit()))
            })
        })?;
    }
    then(steps, |state, _| match &block.tail {
        Some(expr) => source_expr(expr, state, run),
        None => Ok(value(state, Value::unit())),
    })
}

fn source_while(
    state: Source,
    condition: &Expr,
    body: &Block,
    run: &mut SourceRun<'_>,
) -> Check<Vec<Step>> {
    // Evaluate each actual iteration. A feasible path that does not exit
    // within the shared execution budget makes the check fail.
    let mut pending = vec![state];
    let mut exits = Vec::new();
    while let Some(state) = pending.pop() {
        for step in source_expr(condition, state, run)? {
            if let Flow::Value(test) = step.flow {
                for (state, entered) in split(step.state, &test.scalar()?, Relation::Ne)? {
                    if entered {
                        for step in source_block(body, state, run)? {
                            match step.flow {
                                Flow::Value(_) => pending.push(step.state),
                                Flow::Return(_) | Flow::Trap => exits.push(step),
                            }
                        }
                    } else {
                        exits.extend(value(state, Value::unit()));
                    }
                }
            } else {
                exits.push(step);
            }
            if pending.len() + exits.len() > MAX_PATHS {
                return Err("source loop path budget exhausted".into());
            }
        }
    }
    Ok(exits)
}

fn record_root(state: &Source, local: usize) -> Check<()> {
    if !matches!(state.locals.get(local), Some(Some(Value::Record))) {
        return Err("source record projection does not use the borrowed record".into());
    }
    Ok(())
}

fn word_offset(words: usize) -> Check<i64> {
    let words = i64::try_from(words).map_err(|_| "record offset exceeds checker capacity")?;
    if words >= MAX_REGION_BYTES / 8 {
        return Err("record offset exceeds checker capacity".into());
    }
    Ok(-8 * words)
}

fn field(
    state: &Source,
    boundary: &mut Boundary,
    local: usize,
    offset: usize,
    ty: Ty,
) -> Check<i64> {
    record_root(state, local)?;
    let offset = word_offset(offset)?;
    let bits = bits(ty).ok_or("source record access requires a scalar word field")?;
    boundary.declare(offset, Cell { width: 8, bits })?;
    Ok(offset)
}

fn source_expr(expr: &Expr, state: Source, run: &mut SourceRun<'_>) -> Check<Vec<Step>> {
    run.budget.step()?;
    match &expr.kind {
        ExprKind::Unit => Ok(value(state, Value::unit())),
        ExprKind::Number(constant) => {
            Ok(value(state, Value::number(number(i128::from(*constant)))))
        }
        ExprKind::Local(id) | ExprKind::MoveLocal(id) => {
            let local = state
                .locals
                .get(*id)
                .and_then(Clone::clone)
                .ok_or("uninitialized source local")?;
            Ok(value(state, local))
        }
        ExprKind::Len(base) => {
            let bases = source_expr(base, state, run)?;
            then(bases, |state, base| {
                Ok(value(state, Value::number(base.view()?.length)))
            })
        }
        ExprKind::Borrow(base) => {
            let bases = source_expr(base, state, run)?;
            then(bases, |state, base| {
                let view = base.view()?;
                let Ty::Slice {
                    element: Element::Unsigned(8),
                    mutable,
                } = expr.ty
                else {
                    return Err("source borrow requires an approved byte view".into());
                };
                if mutable && !view.mutable {
                    return Err("source borrow exceeds the parent slice permission".into());
                }
                Ok(value(
                    state,
                    Value::View(View {
                        mutable,
                        write: mutable && view.write,
                        ..view
                    }),
                ))
            })
        }
        ExprKind::Subslice { base, start, end } => {
            let bases = source_expr(base, state, run)?;
            then(bases, |state, base| {
                let view = base.view()?;
                let starts = source_expr(start, state, run)?;
                then(starts, |state, start| {
                    let start = start.scalar()?;
                    let ends = source_expr(end, state, run)?;
                    then(ends, |state, end| {
                        let end = end.scalar()?;
                        let view_length = end.clone().sub(start.clone())?;
                        let limits = [
                            start.clone(),
                            view_length.clone(),
                            view.length.clone().sub(end)?,
                        ];
                        bounded(
                            state,
                            &limits,
                            true,
                            Value::View(View {
                                offset: view.offset.clone().add(start.clone())?,
                                length: view_length,
                                ..view.clone()
                            }),
                        )
                    })
                })
            })
        }
        ExprKind::ReadBorrowedField { local, offset } => {
            let mut state = state;
            let offset = field(&state, run.boundary, *local, *offset, expr.ty)?;
            let read = load(run.boundary, &mut state.path, &state.writes, offset, 8)?;
            Ok(value(state, Value::number(read)))
        }
        ExprKind::RecordArray { local, offset, len } => {
            record_root(&state, *local)?;
            let Ty::Slice {
                element: Element::Unsigned(8),
                mutable,
            } = expr.ty
            else {
                return Err("source record view must contain bytes".into());
            };
            if *len == 0 || *len > MAX_REGION_BYTES as usize {
                return Err("source byte array exceeds checker capacity".into());
            }
            let last = offset
                .checked_add(len.div_ceil(8) - 1)
                .ok_or("record array offset overflow")?;
            let offset = word_offset(last)?;
            run.boundary.declare_array(offset, *len)?;
            Ok(value(
                state,
                Value::View(View {
                    offset: number(i128::from(offset)),
                    length: number(*len as i128),
                    mutable,
                    read: run.boundary.read,
                    write: mutable && run.boundary.write,
                }),
            ))
        }
        ExprKind::Index {
            base,
            index,
            checked,
        } => {
            let bases = source_expr(base, state, run)?;
            then(bases, |state, base| {
                let view = base.view()?;
                let indices = source_expr(index, state, run)?;
                then(indices, |state, index| {
                    let index = index.scalar()?;
                    let valid = index_paths(state, &index, &view.length, *checked)?;
                    then(valid, |state, _| {
                        let offset = index.clone().add(view.offset.clone())?;
                        if run.boundary.symbolic_bytes() {
                            if !view.read {
                                return Err(
                                    "source byte read exceeds its declared slice effect".into()
                                );
                            }
                            return Ok(run
                                .boundary
                                .read_slice(state.path.clone(), &state.slice_writes, offset)?
                                .into_iter()
                                .map(|(path, read)| Step {
                                    state: Source {
                                        path,
                                        ..state.clone()
                                    },
                                    flow: Flow::Value(Value::number(read)),
                                })
                                .collect());
                        }
                        let mut steps = Vec::new();
                        for (path, offset) in run.boundary.byte_offsets(&state.path, offset)? {
                            let mut state = Source {
                                path,
                                ..state.clone()
                            };
                            let read =
                                load(run.boundary, &mut state.path, &state.writes, offset, 1)?;
                            steps.extend(value(state, Value::number(read)));
                        }
                        Ok(steps)
                    })
                })
            })
        }
        ExprKind::Cast {
            value: input,
            checked,
        } => {
            let steps = source_expr(input, state, run)?;
            then(steps, |state, input| {
                fit(state, input.scalar()?, expr.ty, *checked)
            })
        }
        ExprKind::WrappingInteger { op, left, right } => {
            let width = bits(expr.ty).ok_or("wrapping arithmetic requires an admitted width")?;
            let steps = source_expr(left, state, run)?;
            then(steps, |state, left| {
                let left = left.scalar()?;
                let steps = source_expr(right, state, run)?;
                then(steps, |state, right| {
                    let right = right.scalar()?;
                    let value = match op {
                        Binary::Add => left.clone().add(right)?,
                        Binary::Subtract => left.clone().sub(right)?,
                        _ => return Err("unsupported source wrapping operation".into()),
                    };
                    Ok(wrapping_paths(&state.path, &value, width)?
                        .into_iter()
                        .map(|(path, residue)| Step {
                            state: Source {
                                path,
                                ..state.clone()
                            },
                            flow: Flow::Value(Value::number(residue)),
                        })
                        .collect())
                })
            })
        }
        ExprKind::Binary {
            op,
            left,
            right,
            checked,
        } => {
            let steps = source_expr(left, state, run)?;
            then(steps, |state, left| {
                let left = left.scalar()?;
                if matches!(op, Binary::And | Binary::Or) {
                    let mut steps = Vec::new();
                    for (state, truth) in split(state, &left, Relation::Ne)? {
                        if truth == (*op == Binary::And) {
                            steps.extend(source_expr(right, state, run)?);
                        } else {
                            steps.extend(value(state, Value::number(number(i128::from(truth)))));
                        }
                    }
                    return Ok(steps);
                }
                let steps = source_expr(right, state, run)?;
                then(steps, |state, right| {
                    binary(state, *op, left.clone(), right.scalar()?, expr.ty, *checked)
                })
            })
        }
        ExprKind::If {
            condition,
            then_body,
            else_body,
        } => {
            let conditions = source_expr(condition, state, run)?;
            then(conditions, |state, condition| {
                let mut steps = Vec::new();
                for (state, truth) in split(state, &condition.scalar()?, Relation::Ne)? {
                    match if truth {
                        Some(then_body)
                    } else {
                        else_body.as_ref()
                    } {
                        Some(block) => steps.extend(source_block(block, state, run)?),
                        None => steps.extend(value(state, Value::unit())),
                    }
                }
                Ok(steps)
            })
        }
        ExprKind::ResultError => Ok(value(state, Value::Words(vec![number(1), number(0)]))),
        ExprKind::ResultSuccess(payload) => {
            let payloads = source_expr(payload, state, run)?;
            then(payloads, |state, payload| {
                Ok(value(
                    state,
                    Value::Words(vec![number(0), payload.scalar()?]),
                ))
            })
        }
        ExprKind::Pack { tag, fields } => {
            let mut words = vec![number(0); expr.ty.words()];
            if let Some(tag) = tag {
                *words
                    .first_mut()
                    .ok_or("source tagged result has no tag word")? = number(i128::from(*tag));
            }
            let mut steps = value(state, Value::Words(words));
            for (offset, field) in fields {
                steps = then(steps, |state, packed| {
                    let packed = packed.words()?;
                    let fields = source_expr(field, state, run)?;
                    then(fields, |state, field| {
                        let field = field.words()?;
                        let mut packed = packed.clone();
                        let end = offset
                            .checked_add(field.len())
                            .ok_or("packed result offset overflow")?;
                        packed
                            .get_mut(*offset..end)
                            .ok_or("packed result exceeds its layout")?
                            .clone_from_slice(&field);
                        Ok(value(state, Value::Words(packed)))
                    })
                })?;
            }
            Ok(steps)
        }
        ExprKind::Project { base, offset } => {
            let bases = source_expr(base, state, run)?;
            then(bases, |state, base| {
                let words = base.words()?;
                let end = offset
                    .checked_add(expr.ty.words())
                    .ok_or("projected field offset overflow")?;
                let field = words
                    .get(*offset..end)
                    .ok_or("projected field exceeds its layout")?;
                Ok(value(state, Value::Words(field.to_vec())))
            })
        }
        ExprKind::MatchTag { value: input, arms } => {
            let inputs = source_expr(input, state, run)?;
            then(inputs, |state, input| {
                source_match(state, input.words()?, arms, run)
            })
        }
        ExprKind::MatchResult {
            value: input,
            success,
            success_body,
            error_body,
        } => {
            let inputs = source_expr(input, state, run)?;
            then(inputs, |state, input| {
                let words = input.words()?;
                let [tag, payload] = words.as_slice() else {
                    return Err("source Result does not have two words".into());
                };
                let mut steps = Vec::new();
                for (mut state, success_path) in split(state, tag, Relation::Eq)? {
                    if success_path {
                        *state
                            .locals
                            .get_mut(*success)
                            .ok_or("unknown source match local")? =
                            Some(Value::number(payload.clone()));
                        steps.extend(source_block(success_body, state, run)?);
                    } else {
                        if !equal(&state.path, tag, &number(1))? {
                            return Err("source Result has an invalid tag".into());
                        }
                        steps.extend(source_block(error_body, state, run)?);
                    }
                    limit(&steps)?;
                }
                Ok(steps)
            })
        }
        ExprKind::Call {
            callee: Callee::Function(function),
            args,
        } => source_call(*function, args, state, run),
        _ => Err("unsupported source expression in native memory validation".into()),
    }
}

fn source_match(
    state: Source,
    words: Vec<Linear>,
    arms: &[TagArm],
    run: &mut SourceRun<'_>,
) -> Check<Vec<Step>> {
    let tag = words.first().ok_or("source match has no tag")?;
    let mut steps = Vec::new();
    let mut pending = vec![state];
    for arm in arms {
        let difference = tag.clone().sub(number(i128::from(arm.tag)))?;
        let mut misses = Vec::new();
        for state in pending {
            for (mut state, matches) in split(state, &difference, Relation::Eq)? {
                if matches {
                    for &(local, offset) in &arm.bindings {
                        let ty = run
                            .local_types
                            .get(local)
                            .ok_or("unknown source match local type")?;
                        let end = offset
                            .checked_add(ty.words())
                            .ok_or("source match field offset overflow")?;
                        let bound = words
                            .get(offset..end)
                            .ok_or("source match field exceeds its layout")?;
                        *state
                            .locals
                            .get_mut(local)
                            .ok_or("unknown source match local")? =
                            Some(Value::Words(bound.to_vec()));
                    }
                    steps.extend(source_block(&arm.body, state, run)?);
                } else {
                    misses.push(state);
                }
            }
            limit(&steps)?;
            limit(&misses)?;
        }
        pending = misses;
    }
    if !pending.is_empty() {
        return Err("source match may have an invalid tag".into());
    }
    Ok(steps)
}

fn source_call(
    function: usize,
    args: &[Expr],
    state: Source,
    run: &mut SourceRun<'_>,
) -> Check<Vec<Step>> {
    let mut pending = vec![(state, Vec::new())];
    let mut output = Vec::new();
    for arg in args {
        let mut next = Vec::new();
        for (state, values) in pending {
            for step in source_expr(arg, state, run)? {
                match step.flow {
                    Flow::Value(value) => {
                        let mut values = values.clone();
                        values.push(value);
                        next.push((step.state, values));
                    }
                    Flow::Return(_) | Flow::Trap => output.push(step),
                }
                limit(&next)?;
                limit(&output)?;
            }
        }
        pending = next;
    }
    for (state, values) in pending {
        output.extend(inline_call(function, values, state, run)?);
        limit(&output)?;
    }
    Ok(output)
}

fn inline_call(
    id: usize,
    values: Vec<Value>,
    mut state: Source,
    run: &mut SourceRun<'_>,
) -> Check<Vec<Step>> {
    let function = run.functions.get(id).ok_or("unknown typed memory callee")?;
    crate::proof_budget::function_depth(&function.body)?;
    if state.depth + 1 >= MAX_CALL_DEPTH {
        return Err("source slice call depth exceeds checker capacity".into());
    }
    if !run.boundary.symbolic_bytes()
        || function.host_io
        || function.locals.len() > 80
        || values.len() != function.parameters
    {
        return Err("source call is outside the byte slice subset".into());
    }
    let parameters = function
        .locals
        .get(..function.parameters)
        .ok_or("missing callee parameter types")?;
    if parameters.iter().map(|ty| ty.words()).sum::<usize>() > 8 || function.result.words() > 8 {
        return Err("source call exceeds the byte slice register ABI".into());
    }
    let mut arguments = Vec::new();
    let mut slices: Vec<View> = Vec::new();
    let mut locals = vec![None; function.locals.len()];
    for (index, (&ty, mut value)) in parameters.iter().zip(values).enumerate() {
        let argument = match (ty, &mut value) {
            (
                Ty::Slice {
                    element: Element::Unsigned(8),
                    mutable,
                },
                Value::View(view),
            ) if mutable == view.mutable => {
                let read = function.reads.contains(&index);
                let write = function.proof.writes.contains(&index);
                if (read && !view.read) || (write && (!mutable || !view.write)) {
                    return Err("source slice call exceeds the parent view's effects".into());
                }
                run.boundary
                    .check_view(&state.path, &view.offset, &view.length)?;
                for prior in &slices {
                    if (mutable || prior.mutable)
                        && !disjoint_slice_views(
                            &state.path,
                            &view.offset,
                            &view.length,
                            &prior.offset,
                            &prior.length,
                        )?
                    {
                        return Err("source call aliases an exclusive slice view".into());
                    }
                }
                view.read = read;
                view.write = write;
                slices.push(view.clone());
                Argument::Slice {
                    offset: view.offset.clone(),
                    length: view.length.clone(),
                    mutable,
                }
            }
            (
                Ty::Bool | Ty::Unsigned(_) | Ty::FrameResult(_) | Ty::Aggregate { .. },
                Value::Words(words),
            ) if words.len() == ty.words() => {
                if let Some(width) = bits(ty) {
                    check_width(&state.path, &words[0], width)?;
                }
                Argument::Words(words.clone())
            }
            _ => return Err("source call argument is outside the byte slice ABI".into()),
        };
        locals[index] = Some(value);
        arguments.push(argument);
    }
    contract::check_call_requirements(
        &state.path,
        &function.proof.requires,
        &arguments
            .iter()
            .zip(parameters)
            .map(|(argument, &ty)| argument.parameter(ty))
            .collect::<Vec<_>>(),
    )?;
    // The callee inherits the arena state. Only its narrowed views are live
    // until the caller's locals are restored, including after a trap.
    let caller_locals = std::mem::replace(&mut state.locals, locals);
    let caller_calls = std::mem::take(&mut state.calls);
    let depth = state.depth;
    state.depth += 1;
    let caller_types = std::mem::replace(&mut run.local_types, &function.locals);
    let steps = source_block(&function.body, state, run);
    run.local_types = caller_types;
    let mut steps = steps?;
    for step in &mut steps {
        let result = match &step.flow {
            Flow::Value(value) | Flow::Return(value) => {
                let words = value.clone().words()?;
                if words.len() != function.result.words() {
                    return Err("source callee return has the wrong layout".into());
                }
                Some(words)
            }
            Flow::Trap => None,
        };
        let children = std::mem::replace(&mut step.state.calls, caller_calls.clone());
        step.state.calls.push(CallEvent {
            function: id,
            depth: depth + 1,
            arguments: arguments.clone(),
            result: result.clone(),
        });
        step.state.calls.extend(children);
        step.state.locals.clone_from(&caller_locals);
        step.state.depth = depth;
        step.flow = result.map_or(Flow::Trap, |words| Flow::Value(Value::Words(words)));
    }
    Ok(steps)
}

fn source_store(
    state: Source,
    base: &Expr,
    index: &Expr,
    element: &Expr,
    run: &mut SourceRun<'_>,
) -> Check<Vec<Step>> {
    let bases = source_expr(base, state, run)?;
    then(bases, |state, base| {
        let view = base.view()?;
        if !view.mutable {
            return Err("source store requires a mutable byte view".into());
        }
        let indices = source_expr(index, state, run)?;
        then(indices, |state, index| {
            let index = index.scalar()?;
            let valid = index_paths(state, &index, &view.length, true)?;
            then(valid, |state, _| {
                let address = index.clone().add(view.offset.clone())?;
                if run.boundary.symbolic_bytes() {
                    if !view.write {
                        return Err("source byte store exceeds its declared slice effect".into());
                    }
                    let elements = source_expr(element, state, run)?;
                    return then(elements, |mut state, element| {
                        run.boundary.store_slice(
                            &state.path,
                            &mut state.slice_writes,
                            address.clone(),
                            element.scalar()?,
                        )?;
                        Ok(value(state, Value::unit()))
                    });
                }
                let mut steps = Vec::new();
                for (path, offset) in run.boundary.byte_offsets(&state.path, address)? {
                    let state = Source {
                        path,
                        ..state.clone()
                    };
                    let elements = source_expr(element, state, run)?;
                    steps.extend(then(elements, |mut state, element| {
                        store(
                            run.boundary,
                            &state.path,
                            &mut state.writes,
                            offset,
                            1,
                            element.scalar()?,
                        )?;
                        Ok(value(state, Value::unit()))
                    })?);
                }
                Ok(steps)
            })
        })
    })
}

fn split(state: Source, condition: &Linear, relation: Relation) -> Check<Vec<(Source, bool)>> {
    let mut states = Vec::new();
    for truth in [false, true] {
        let relation = if truth { relation } else { relation.negate() };
        for path in restrict(&state.path, condition, relation)? {
            states.push((
                Source {
                    path,
                    ..state.clone()
                },
                truth,
            ));
        }
    }
    Ok(states)
}

fn bounded(state: Source, bounds: &[Linear], checked: bool, result: Value) -> Check<Vec<Step>> {
    let mut state = Some(state);
    let mut steps = Vec::new();
    for bound in bounds {
        let Some(current) = state.take() else { break };
        for (candidate, valid) in split(current, bound, Relation::Ge)? {
            if valid {
                state = Some(candidate);
            } else if checked {
                steps.push(Step {
                    state: candidate,
                    flow: Flow::Trap,
                });
            } else {
                return Err("unchecked source operation may exceed its bounds".into());
            }
        }
    }
    if let Some(state) = state {
        steps.extend(value(state, result));
    }
    Ok(steps)
}

fn index_paths(state: Source, index: &Linear, length: &Linear, checked: bool) -> Check<Vec<Step>> {
    let ceiling = length.clone().sub(index.clone())?.sub(number(1))?;
    bounded(state, &[index.clone(), ceiling], checked, Value::unit())
}

fn fit(state: Source, result: Linear, ty: Ty, checked: bool) -> Check<Vec<Step>> {
    let width = bits(ty).ok_or("source arithmetic requires a scalar width")?;
    let ceiling = number(modulus(width) - 1).sub(result.clone())?;
    bounded(
        state,
        &[result.clone(), ceiling],
        checked,
        Value::number(result),
    )
}

fn binary(
    state: Source,
    op: Binary,
    left: Linear,
    right: Linear,
    ty: Ty,
    checked: bool,
) -> Check<Vec<Step>> {
    let relation = match op {
        Binary::Add => return fit(state, left.add(right)?, ty, checked),
        Binary::Subtract => return fit(state, left.sub(right)?, ty, checked),
        Binary::Multiply => return fit(state, multiply(left, right)?, ty, checked),
        Binary::ShiftLeft if right.terms.is_empty() && matches!(ty, Ty::Unsigned(_)) => {
            let width = bits(ty).ok_or("source left shift requires a scalar width")?;
            let Some(shift) = u8::try_from(right.constant)
                .ok()
                .filter(|&shift| shift < width)
            else {
                if !checked {
                    return Err("unchecked source left shift can exceed the word width".into());
                }
                return Ok(vec![Step {
                    state,
                    flow: Flow::Trap,
                }]);
            };
            let shifted = left.scale(modulus(shift))?;
            if shifted.terms.is_empty() {
                return Ok(value(
                    state,
                    Value::number(number(shifted.constant.rem_euclid(modulus(width)))),
                ));
            }
            // A symbolic result must fit without modular truncation.
            return fit(state, shifted, ty, false);
        }
        Binary::Equal => Relation::Eq,
        Binary::NotEqual => Relation::Ne,
        Binary::Less => Relation::Lt,
        Binary::LessEqual => Relation::Le,
        Binary::Greater => Relation::Gt,
        Binary::GreaterEqual => Relation::Ge,
        _ => return Err("unsupported source arithmetic in native memory validation".into()),
    };
    Ok(split(state, &left.sub(right)?, relation)?
        .into_iter()
        .map(|(state, truth)| Step {
            state,
            flow: Flow::Value(Value::number(number(i128::from(truth)))),
        })
        .collect())
}

#[cfg(test)]
mod depth_tests {
    use super::*;

    fn deep_casts() -> Expr {
        let mut value = Expr {
            ty: Ty::Unsigned(8),
            kind: ExprKind::Number(1),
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

    fn check(program: &crate::ir::Program, id: usize) -> Check<Vec<Execution>> {
        let mut boundary = Boundary {
            layout: super::super::RegionLayout::Slice(number(1)),
            read: true,
            write: false,
            slice_reads: Default::default(),
        };
        execute(
            &program.functions[id],
            vec![Some(Value::View(View {
                offset: number(0),
                length: number(1),
                mutable: false,
                read: true,
                write: false,
            }))],
            Path::new(),
            &mut boundary,
            &program.functions,
        )
    }

    #[test]
    fn symbolic_memory_proofs_preflight_root_and_callee_depth_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = crate::parser::parse_source(
                    "function helper(bytes: &Slice<UInt8>) -> UInt8 effects { read(bytes) } { 1 }\n\
                     function read(bytes: &Slice<UInt8>) -> UInt8 effects { read(bytes) } { helper(bytes) }\n\
                     function main() -> UInt8 { 0 }",
                )
                .unwrap();
                let mut program = crate::elaborate::elaborate(&source, &[], false).unwrap();
                let find = |name: &str| {
                    program.functions.iter().position(|f| f.name == name).unwrap()
                };
                let read = find("read");
                let helper = find("helper");
                let shallow = check(&program, read).unwrap();
                assert_eq!(shallow.len(), 1);
                assert_eq!(shallow[0].result, Some(vec![number(1)]));

                program.functions[helper].body.tail = Some(Box::new(deep_casts()));
                assert_eq!(
                    check(&program, read).err().unwrap(),
                    "proof resource budget exhausted (nesting depth)"
                );
                program.functions[read].body.tail = Some(Box::new(deep_casts()));
                assert_eq!(
                    check(&program, read).err().unwrap(),
                    "proof resource budget exhausted (nesting depth)"
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
