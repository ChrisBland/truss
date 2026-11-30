// Copyright Bret Taylor

//! Project executable instructions into the independent single-view model.

use std::{cell::Cell, collections::BTreeSet, fmt::Write as _};

use crate::ir::{Binary, Block, Callee, Element, Expr, ExprKind, Program, ScopeCheck, Stmt, Ty};

use super::super::{Checked, SLICE, WORD, local, result_slot};

const OUTSIDE: &str = "typed operation is outside the independent sequential model";
const MAX_DEPTH: usize = 128;
const MAX_NODES: usize = 2048;

pub(super) fn encode(program: &Program, root: usize) -> Checked<String> {
    let project = |shared| {
        Context {
            program,
            active: BTreeSet::new(),
            remaining: MAX_NODES,
            shared,
            edges: Vec::new(),
        }
        .function(root, 0)
    };
    let body = project(false).or_else(|_| project(true))?;
    let mut wire = String::from("truss-sequential-model-v1\n[");
    let mut sites = String::from("[[[],0]");
    write_command(&body, &mut wire, &mut sites, &mut Vec::new())?;
    writeln!(wire, ",{sites}]]").unwrap();
    Ok(wire)
}

enum Command {
    Leaf(String),
    Seq(Box<Self>, Box<Self>),
    Branch(String, Box<Self>, Box<Self>),
    Loop(usize, String, Box<Self>),
    Call {
        target: usize,
        view: Option<(String, String)>,
        arguments: Vec<String>,
        body: Box<Self>,
    },
    ReadCall {
        target: usize,
        tagged: bool,
        arguments: Vec<String>,
        body: Box<Self>,
    },
}

impl Command {
    fn skip() -> Self {
        Self::Leaf(r#"["skip"]"#.into())
    }

    fn sequence(commands: Vec<Self>) -> Self {
        let mut commands = commands.into_iter().rev();
        let last = commands.next().unwrap_or_else(Self::skip);
        commands.fold(last, |rest, first| {
            Self::Seq(Box::new(first), Box::new(rest))
        })
    }
}

#[derive(Clone, Copy)]
enum Target {
    Discard,
    Return,
    Local(usize),
}

struct Context<'a> {
    program: &'a Program,
    active: BTreeSet<usize>,
    remaining: usize,
    shared: bool,
    edges: Vec<BTreeSet<usize>>,
}

struct Locals<'a> {
    result: usize,
    temporary: Cell<usize>,
    view: Option<Ty>,
    primary: Option<usize>,
    unit_result: bool,
    types: &'a [Ty],
}

const LANES: usize = 8;

impl Locals<'_> {
    fn slot(&self, slot: usize) -> Checked<usize> {
        if self.view.is_some() {
            local(slot, self.result).map_err(|_| OUTSIDE.into())
        } else if slot != self.result {
            slot.checked_mul(LANES).ok_or_else(|| OUTSIDE.into())
        } else {
            Err(OUTSIDE.into())
        }
    }

    fn temporary(&self) -> usize {
        let slot = self.temporary.get();
        if self.view.is_none() {
            self.temporary.set(slot + LANES);
        }
        slot
    }

    fn primary_local(&self, value: &Expr) -> bool {
        value.ty == SLICE
            && matches!(value.kind, ExprKind::Local(slot) if self.primary == Some(slot))
    }

    fn borrows_primary(&self, value: &Expr) -> bool {
        self.primary_local(value)
            || matches!(&value.kind, ExprKind::Borrow(base) if self.primary_local(base))
    }
}

fn shared_view(ty: Ty) -> Option<Element> {
    match ty {
        Ty::Slice {
            element: element @ (Element::Unsigned(8 | 64) | Element::Record { .. }),
            mutable: false,
        } => Some(element),
        _ => None,
    }
}

fn shared_local(value: &Expr) -> Option<usize> {
    shared_view(value.ty)?;
    match &value.kind {
        ExprKind::Local(slot) => Some(*slot),
        ExprKind::Borrow(base) if base.ty == value.ty => match base.kind {
            ExprKind::Local(slot) => Some(slot),
            _ => None,
        },
        _ => None,
    }
}

fn is_view_local(value: &Expr, view: Ty) -> bool {
    value.ty == view && matches!(value.kind, ExprKind::Local(0))
}

fn is_full_view(value: &Expr, view: Ty) -> bool {
    value.ty == view
        && (is_view_local(value, view)
            || matches!(&value.kind, ExprKind::Borrow(base) if is_view_local(base, view)))
}

impl Context<'_> {
    fn spend(&mut self, depth: usize) -> Checked<()> {
        if depth > MAX_DEPTH || self.remaining == 0 {
            return Err("independent sequential model budget exhausted".into());
        }
        self.remaining -= 1;
        Ok(())
    }

    fn function(&mut self, id: usize, depth: usize) -> Checked<Command> {
        self.spend(depth)?;
        if !self.active.insert(id) {
            return Err("recursive call is outside the independent sequential model".into());
        }
        let function = self.program.functions.get(id).ok_or(OUTSIDE)?;
        if !function.has_proof
            || !function.proof.no_trap
            || !function.proof.terminates
            || function.borrowed_result.is_some()
            || function.host_io
        {
            return Err(OUTSIDE.into());
        }
        let result = result_slot(function)?;
        if result < function.parameters || result >= function.locals.len() {
            return Err(OUTSIDE.into());
        }
        let locals = if self.shared {
            let parameters = &function.locals[..function.parameters];
            let mut exclusive = parameters
                .iter()
                .enumerate()
                .filter_map(|(slot, &ty)| (ty == SLICE).then_some(slot));
            let primary = exclusive.next();
            if exclusive.next().is_some()
                || !function
                    .proof
                    .writes
                    .iter()
                    .all(|&slot| primary == Some(slot))
                || !parameters
                    .iter()
                    .all(|&ty| ty == WORD || ty == SLICE || shared_view(ty).is_some())
                || !function.locals[function.parameters..]
                    .iter()
                    .enumerate()
                    .all(|(slot, &ty)| {
                        slot + function.parameters == result
                            || matches!(ty, Ty::Unsigned(8 | 64))
                            || self.record_lanes(ty).is_some()
                            || self.tagged_result(ty)
                    })
                || !function.reads.iter().all(|&slot| {
                    primary == Some(slot)
                        || (slot < function.parameters
                            && shared_view(function.locals[slot]).is_some())
                })
                || (!matches!(function.result, WORD | Ty::Unit)
                    && !self.tagged_result(function.result))
            {
                return Err(OUTSIDE.into());
            }
            Locals {
                result,
                temporary: Cell::new(function.locals.len() * LANES),
                view: None,
                primary,
                unit_result: function.result == Ty::Unit,
                types: &function.locals,
            }
        } else {
            let view = *function.locals.first().ok_or(OUTSIDE)?;
            if function.parameters == 0
                || (view != SLICE && !matches!(shared_view(view), Some(Element::Unsigned(8 | 64))))
                || !function.locals[1..].iter().all(|&ty| ty == WORD)
                || function.result != WORD
                || (view != SLICE && !function.proof.writes.is_empty())
                || function
                    .reads
                    .iter()
                    .chain(&function.proof.writes)
                    .any(|&slot| slot != 0)
            {
                return Err(OUTSIDE.into());
            }
            Locals {
                result,
                temporary: Cell::new(function.locals.len() - 2),
                view: Some(view),
                primary: (view == SLICE).then_some(0),
                unit_result: false,
                types: &function.locals,
            }
        };
        let mut loops = 0;
        self.edges.push(BTreeSet::new());
        let body = self.block(
            &function.body,
            Target::Return,
            &locals,
            &mut loops,
            depth + 1,
        )?;
        if self.edges.pop().ok_or(OUTSIDE)? != function.calls.iter().copied().collect() {
            return Err("independent sequential model omitted a typed call edge".into());
        }
        self.active.remove(&id);
        Ok(body)
    }

    fn record_lanes(&self, ty: Ty) -> Option<usize> {
        let Ty::Aggregate { id, words } = ty else {
            return None;
        };
        (self.program.scalar_value_aggregates.contains(&id) && usize::from(words) <= LANES)
            .then_some(usize::from(words))
    }

    fn tagged_result(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Aggregate { id, words: 1..=8 }
            if !self.program.opaque_types.contains_key(&id) && !self.program.owned_aggregates.contains_key(&id)
                && !self.program.resource_types.contains(&id))
    }

    fn block(
        &mut self,
        block: &Block,
        tail: Target,
        locals: &Locals,
        loops: &mut usize,
        depth: usize,
    ) -> Checked<Command> {
        self.spend(depth)?;
        let mut commands = Vec::new();
        for statement in &block.statements {
            self.spend(depth)?;
            let level = depth + commands.len();
            let command = match statement {
                Stmt::Assert(_)
                | Stmt::ApplyLemma { .. }
                | Stmt::ScopeCheck(ScopeCheck::EndLoans) => continue,
                Stmt::Set(slot, value) => {
                    let slot = locals.slot(*slot)?;
                    self.expression(value, Target::Local(slot), locals, loops, level)?
                }
                Stmt::Store { base, index, value } if locals.primary_local(base) => {
                    let index = self.word(index, locals, level + 1)?;
                    let value = self.word(value, locals, level + 1)?;
                    Command::Leaf(format!(r#"["store",{index},{value}]"#))
                }
                Stmt::Return(value) => {
                    self.expression(value, Target::Return, locals, loops, level)?
                }
                Stmt::Eval(value) => {
                    self.expression(value, Target::Discard, locals, loops, level)?
                }
                Stmt::While {
                    condition,
                    body,
                    proof,
                } => {
                    if proof.invariants.is_empty() || proof.decreases.is_none() {
                        return Err(OUTSIDE.into());
                    }
                    let id = *loops;
                    *loops += 1;
                    let condition = self.test(condition, locals, level + 1)?;
                    let body = self.block(body, Target::Discard, locals, loops, level + 1)?;
                    Command::Loop(id, condition, Box::new(body))
                }
                _ => return Err(OUTSIDE.into()),
            };
            commands.push(command);
        }
        if let Some(value) = &block.tail {
            commands.push(self.expression(value, tail, locals, loops, depth + commands.len())?);
        } else if locals.unit_result && matches!(tail, Target::Return) {
            commands.push(Command::Leaf(r#"["return",0]"#.into()));
        }
        Ok(Command::sequence(commands))
    }

    fn expression(
        &mut self,
        value: &Expr,
        target: Target,
        locals: &Locals,
        loops: &mut usize,
        depth: usize,
    ) -> Checked<Command> {
        self.spend(depth)?;
        match &value.kind {
            ExprKind::If {
                condition,
                then_body,
                else_body,
            } => {
                let test = self.test(condition, locals, depth + 1)?;
                let yes = self.block(then_body, target, locals, loops, depth + 1)?;
                let no = if let Some(other) = else_body {
                    self.block(other, target, locals, loops, depth + 1)?
                } else if matches!(target, Target::Discard) {
                    Command::skip()
                } else {
                    return Err(OUTSIDE.into());
                };
                return Ok(Command::Branch(test, Box::new(yes), Box::new(no)));
            }
            ExprKind::Call {
                callee: Callee::Function(id),
                args,
            } if value.ty == WORD
                || (self.shared && (value.ty == Ty::Unit || self.tagged_result(value.ty))) =>
            {
                if value.erased_call.is_some() {
                    return Err(OUTSIDE.into());
                }
                self.edges.last_mut().ok_or(OUTSIDE)?.insert(*id);
                let slot = match target {
                    Target::Local(slot) => slot,
                    _ => locals.temporary(),
                };
                let call = if let Some(view_type) = locals.view {
                    let Some((view, arguments)) = args.split_first() else {
                        return Err(OUTSIDE.into());
                    };
                    let view = match &view.kind {
                        _ if is_full_view(view, view_type) => None,
                        ExprKind::Subslice { base, start, end }
                            if view.ty == view_type && is_full_view(base, view_type) =>
                        {
                            Some((
                                self.word(start, locals, depth + 1)?,
                                self.word(end, locals, depth + 1)?,
                            ))
                        }
                        _ => return Err(OUTSIDE.into()),
                    };
                    let arguments = arguments
                        .iter()
                        .map(|arg| self.word(arg, locals, depth + 1))
                        .collect::<Checked<Vec<_>>>()?;
                    Command::Call {
                        target: slot,
                        view,
                        arguments,
                        body: Box::new(self.function(*id, depth + 1)?),
                    }
                } else {
                    let arguments = args
                        .iter()
                        .enumerate()
                        .map(|(raw, arg)| self.read_argument(raw, arg, locals, depth + 1))
                        .collect::<Checked<Vec<_>>>()?;
                    Command::ReadCall {
                        target: slot,
                        tagged: self.tagged_result(value.ty),
                        arguments,
                        body: Box::new(self.function(*id, depth + 1)?),
                    }
                };
                return Ok(if matches!(target, Target::Return) {
                    let ret = Command::Leaf(if !self.tagged_result(value.ty) {
                        format!(r#"["return",["local",{slot}]]"#)
                    } else {
                        format!(r#"["forward-tag",{slot}]"#)
                    });
                    Command::Seq(Box::new(call), Box::new(ret))
                } else {
                    call
                });
            }
            ExprKind::MatchTag { value, arms } if self.shared && self.tagged_result(value.ty) => {
                let (slot, prepare) = if let ExprKind::Local(slot) = value.kind {
                    (locals.slot(slot)?, None)
                } else {
                    let slot = locals.temporary();
                    (
                        slot,
                        Some(self.expression(
                            value,
                            Target::Local(slot),
                            locals,
                            loops,
                            depth + 1,
                        )?),
                    )
                };
                let mut cases = Vec::new();
                for arm in arms {
                    let mut commands = Vec::new();
                    for &(target, source) in &arm.bindings {
                        let ty = *locals.types.get(target).ok_or(OUTSIDE)?;
                        let lanes = if matches!(ty, Ty::Unsigned(8 | 64)) {
                            1
                        } else {
                            self.record_lanes(ty).ok_or(OUTSIDE)?
                        };
                        if source == 0 || source + lanes > value.ty.words() {
                            return Err(OUTSIDE.into());
                        }
                        let destination = locals.slot(target)?;
                        commands.extend((0..lanes).map(|lane| {
                            Command::Leaf(format!(
                                r#"["assign",{},["local",{}]]"#,
                                destination + lane,
                                slot + source + lane
                            ))
                        }));
                    }
                    commands.push(self.block(&arm.body, target, locals, loops, depth + 1)?);
                    let test = format!(r#"["equal",["local",{slot}],{}]"#, arm.tag);
                    cases.push((test, Command::sequence(commands)));
                }
                let dispatch = cases.into_iter().rev().fold(
                    Command::Leaf(r#"["reject-tag"]"#.into()),
                    |alternative, (test, body)| {
                        Command::Branch(test, Box::new(body), Box::new(alternative))
                    },
                );
                return Ok(match prepare {
                    Some(command) => Command::Seq(Box::new(command), Box::new(dispatch)),
                    None => dispatch,
                });
            }
            ExprKind::Pack {
                tag: Some(tag),
                fields,
            } if self.shared && matches!(target, Target::Return) => {
                let fields = self.pack_fields(fields, locals, depth + 1)?;
                let fields = fields
                    .into_iter()
                    .map(|(offset, value)| format!("[{offset},{value}]"))
                    .collect::<Vec<_>>()
                    .join(",");
                return Ok(Command::Leaf(format!(r#"["return-tag",{tag},[{fields}]]"#)));
            }
            ExprKind::Index {
                base,
                index,
                checked: true,
            } if self.shared && self.record_lanes(value.ty).is_some() => {
                let Target::Local(slot) = target else {
                    return Err(OUTSIDE.into());
                };
                let source = shared_local(base).ok_or(OUTSIDE)?;
                if !matches!(shared_view(base.ty), Some(Element::Record { .. })) {
                    return Err(OUTSIDE.into());
                }
                let index = self.word(index, locals, depth + 1)?;
                let commands = (0..self.record_lanes(value.ty).ok_or(OUTSIDE)?)
                    .map(|lane| {
                        Command::Leaf(format!(
                            r#"["assign",{},["view-field",{source},{lane},64,{index}]]"#,
                            slot + lane
                        ))
                    })
                    .collect();
                return Ok(Command::sequence(commands));
            }
            ExprKind::Local(source) if self.shared && self.record_lanes(value.ty).is_some() => {
                let Target::Local(slot) = target else {
                    return Err(OUTSIDE.into());
                };
                let source = locals.slot(*source)?;
                let commands = (0..self.record_lanes(value.ty).ok_or(OUTSIDE)?)
                    .map(|lane| {
                        Command::Leaf(format!(
                            r#"["assign",{},["local",{}]]"#,
                            slot + lane,
                            source + lane
                        ))
                    })
                    .collect();
                return Ok(Command::sequence(commands));
            }
            ExprKind::Pack { tag: None, fields }
                if self.shared && self.record_lanes(value.ty).is_some() =>
            {
                let Target::Local(slot) = target else {
                    return Err(OUTSIDE.into());
                };
                let commands = self
                    .pack_fields(fields, locals, depth + 1)?
                    .into_iter()
                    .map(|(lane, word)| {
                        Command::Leaf(format!(r#"["assign",{},{word}]"#, slot + lane))
                    })
                    .collect();
                return Ok(Command::sequence(commands));
            }
            ExprKind::Unit if matches!(target, Target::Discard) => return Ok(Command::skip()),
            ExprKind::Unit if locals.unit_result && matches!(target, Target::Return) => {
                return Ok(Command::Leaf(r#"["return",0]"#.into()));
            }
            _ => {}
        }
        let rendered = self.word(value, locals, depth + 1)?;
        Ok(Command::Leaf(match target {
            Target::Return => format!(r#"["return",{rendered}]"#),
            Target::Local(slot) => format!(r#"["assign",{slot},{rendered}]"#),
            Target::Discard => format!(r#"["assign",{},{rendered}]"#, locals.temporary()),
        }))
    }

    fn read_argument(
        &mut self,
        slot: usize,
        value: &Expr,
        locals: &Locals,
        depth: usize,
    ) -> Checked<String> {
        self.spend(depth)?;
        if value.ty == WORD {
            let scalar = self.word(value, locals, depth + 1)?;
            return Ok(format!(r#"["scalar",{},{scalar}]"#, slot * LANES));
        }
        if value.ty == SLICE && locals.borrows_primary(value) {
            return Ok(r#"["exclusive"]"#.into());
        }
        if matches!(shared_view(value.ty), Some(Element::Unsigned(64)))
            && locals.borrows_primary(value)
        {
            return Ok(format!(r#"["primary",{slot}]"#));
        }
        if let ExprKind::Subslice { base, start, end } = &value.kind
            && matches!(shared_view(value.ty), Some(Element::Unsigned(64)))
            && locals.borrows_primary(base)
        {
            let start = self.word(start, locals, depth + 1)?;
            let end = self.word(end, locals, depth + 1)?;
            return Ok(format!(r#"["primary-window",{slot},{start},{end}]"#));
        }
        if let Some(source) = shared_local(value) {
            return Ok(format!(r#"["whole",{slot},{source}]"#));
        }
        if let ExprKind::Subslice { base, start, end } = &value.kind
            && base.ty == value.ty
            && let Some(source) = shared_local(base)
        {
            let start = self.word(start, locals, depth + 1)?;
            let end = self.word(end, locals, depth + 1)?;
            return Ok(format!(r#"["window",{slot},{source},{start},{end}]"#));
        }
        Err(OUTSIDE.into())
    }

    fn pack_fields(
        &mut self,
        fields: &[(usize, Expr)],
        locals: &Locals,
        depth: usize,
    ) -> Checked<Vec<(usize, String)>> {
        self.spend(depth)?;
        let mut output = Vec::new();
        for (offset, value) in fields {
            if let ExprKind::Pack { tag: None, fields } = &value.kind
                && self.record_lanes(value.ty).is_some()
            {
                output.extend(
                    self.pack_fields(fields, locals, depth + 1)?
                        .into_iter()
                        .map(|(lane, word)| (offset + lane, word)),
                );
            } else if let ExprKind::Local(slot) = value.kind
                && let Some(lanes) = self.record_lanes(value.ty)
            {
                let base = locals.slot(slot)?;
                output.extend(
                    (0..lanes).map(|lane| (offset + lane, format!(r#"["local",{}]"#, base + lane))),
                );
            } else {
                output.push((*offset, self.word(value, locals, depth + 1)?));
            }
        }
        Ok(output)
    }

    fn word(&mut self, value: &Expr, locals: &Locals, depth: usize) -> Checked<String> {
        self.spend(depth)?;
        if value.ty != WORD && !(self.shared && value.ty == Ty::Unsigned(8)) {
            return Err(OUTSIDE.into());
        }
        Ok(match &value.kind {
            ExprKind::Number(n) => n.to_string(),
            ExprKind::Local(slot) => {
                let slot = locals.slot(*slot)?;
                format!(r#"["local",{slot}]"#)
            }
            ExprKind::Len(slice) => {
                if locals.primary_local(slice)
                    || locals.view.is_some_and(|view| is_view_local(slice, view))
                {
                    r#"["length"]"#.into()
                } else if self.shared {
                    format!(r#"["view-length",{}]"#, shared_local(slice).ok_or(OUTSIDE)?)
                } else {
                    return Err(OUTSIDE.into());
                }
            }
            ExprKind::Index {
                base,
                index,
                checked: true,
            } => {
                let index = self.word(index, locals, depth + 1)?;
                if locals.primary_local(base)
                    || locals.view.is_some_and(|view| is_view_local(base, view))
                {
                    format!(r#"["load",{index}]"#)
                } else if self.shared {
                    let source = shared_local(base).ok_or(OUTSIDE)?;
                    let width = value.ty.integer_bits().ok_or(OUTSIDE)?;
                    format!(r#"["view-field",{source},0,{width},{index}]"#)
                } else {
                    return Err(OUTSIDE.into());
                }
            }
            ExprKind::Project { base, offset }
                if self.shared
                    && self
                        .record_lanes(base.ty)
                        .is_some_and(|lanes| *offset < lanes) =>
            {
                match &base.kind {
                    ExprKind::Local(slot) => {
                        format!(r#"["local",{}]"#, locals.slot(*slot)? + offset)
                    }
                    ExprKind::Index {
                        base,
                        index,
                        checked: true,
                    } => {
                        let source = shared_local(base).ok_or(OUTSIDE)?;
                        let index = self.word(index, locals, depth + 1)?;
                        let width = value.ty.integer_bits().ok_or(OUTSIDE)?;
                        format!(r#"["view-field",{source},{offset},{width},{index}]"#)
                    }
                    _ => return Err(OUTSIDE.into()),
                }
            }
            ExprKind::Cast { value: byte, .. } if byte.ty == Ty::Unsigned(8) => {
                if self.shared && value.ty == WORD {
                    return self.word(byte, locals, depth + 1);
                }
                let ExprKind::Index {
                    base,
                    index,
                    checked: true,
                } = &byte.kind
                else {
                    return Err(OUTSIDE.into());
                };
                if !is_view_local(
                    base,
                    Ty::Slice {
                        element: Element::Unsigned(8),
                        mutable: false,
                    },
                ) {
                    return Err(OUTSIDE.into());
                }
                format!(r#"["load-byte",{}]"#, self.word(index, locals, depth + 1)?)
            }
            ExprKind::Binary {
                op: op @ (Binary::Add | Binary::Subtract | Binary::Modulo),
                left,
                right,
                checked: true,
            } if value.ty == WORD => {
                let left = self.word(left, locals, depth + 1)?;
                let right = self.word(right, locals, depth + 1)?;
                let name = match op {
                    Binary::Add => "add",
                    Binary::Subtract => "sub",
                    _ => "rem",
                };
                format!(r#"["{name}",{left},{right}]"#)
            }
            ExprKind::Binary {
                op: Binary::BitXor,
                left,
                right,
                ..
            } if value.ty == WORD => {
                let left = self.word(left, locals, depth + 1)?;
                let right = self.word(right, locals, depth + 1)?;
                format!(r#"["xor",{left},{right}]"#)
            }
            ExprKind::WrappingInteger {
                op: Binary::Multiply,
                left,
                right,
            } if value.ty == WORD => {
                let left = self.word(left, locals, depth + 1)?;
                let right = self.word(right, locals, depth + 1)?;
                format!(r#"["wrapping-mul",{left},{right}]"#)
            }
            _ => return Err(OUTSIDE.into()),
        })
    }

    fn test(&mut self, value: &Expr, locals: &Locals, depth: usize) -> Checked<String> {
        self.spend(depth)?;
        if value.ty != Ty::Bool {
            return Err(OUTSIDE.into());
        }
        Ok(match &value.kind {
            ExprKind::Number(0) => "false".into(),
            ExprKind::Number(1) => "true".into(),
            ExprKind::Binary {
                op:
                    op @ (Binary::Less
                    | Binary::Equal
                    | Binary::NotEqual
                    | Binary::LessEqual
                    | Binary::Greater
                    | Binary::GreaterEqual),
                left,
                right,
                ..
            } => {
                let left = self.word(left, locals, depth + 1)?;
                let right = self.word(right, locals, depth + 1)?;
                let (name, negate) = match op {
                    Binary::Equal => ("equal", false),
                    Binary::NotEqual => ("equal", true),
                    Binary::LessEqual => ("less-equal", false),
                    Binary::Greater => ("less-equal", true),
                    Binary::GreaterEqual => ("less", true),
                    _ => ("less", false),
                };
                let comparison = format!(r#"["{name}",{left},{right}]"#);
                if negate {
                    format!(r#"["not",{comparison}]"#)
                } else {
                    comparison
                }
            }
            ExprKind::Binary {
                op: op @ (Binary::And | Binary::Or),
                left,
                right,
                ..
            } => {
                let left = self.test(left, locals, depth + 1)?;
                let right = self.test(right, locals, depth + 1)?;
                let name = if *op == Binary::And { "and" } else { "or" };
                format!(r#"["{name}",{left},{right}]"#)
            }
            _ => return Err(OUTSIDE.into()),
        })
    }
}

// The path is pushed root-to-leaf. The Lean planner uses cons, so emit it reversed.
fn write_site(sites: &mut String, path: &[u8], kind: u8) {
    sites.push_str(",[[");
    for (offset, child) in path.iter().rev().enumerate() {
        if offset != 0 {
            sites.push(',');
        }
        write!(sites, "{child}").unwrap();
    }
    write!(sites, "],{kind}]").unwrap();
}

fn write_command(
    command: &Command,
    code: &mut String,
    sites: &mut String,
    path: &mut Vec<u8>,
) -> Checked<()> {
    if path.len() > MAX_DEPTH {
        return Err("independent sequential model budget exhausted".into());
    }
    fn child(
        command: &Command,
        code: &mut String,
        sites: &mut String,
        path: &mut Vec<u8>,
        index: u8,
    ) -> Checked<()> {
        path.push(index);
        let result = write_command(command, code, sites, path);
        path.pop();
        result
    }
    match command {
        Command::Leaf(text) => code.push_str(text),
        Command::Seq(first, second) | Command::Branch(_, first, second) => {
            if let Command::Branch(test, ..) = command {
                write!(code, r#"["branch",{test},"#).unwrap();
            } else {
                code.push_str(r#"["seq","#);
            }
            child(first, code, sites, path, 0)?;
            code.push(',');
            child(second, code, sites, path, 1)?;
            code.push(']');
        }
        Command::Loop(id, test, body) => {
            write!(code, r#"["loop",{id},{test},"#).unwrap();
            child(body, code, sites, path, 0)?;
            code.push(']');
            write_site(sites, path, 1);
            write_site(sites, path, 2);
        }
        Command::Call {
            target,
            view,
            arguments,
            body,
        } => {
            if let Some((start, stop)) = view {
                write!(code, r#"["view-call",{target},{start},{stop},"#).unwrap();
            } else {
                write!(code, r#"["call",{target},"#).unwrap();
            }
            write!(code, "[{}],", arguments.join(",")).unwrap();
            write_site(sites, path, 3);
            child(body, code, sites, path, 0)?;
            code.push(']');
        }
        Command::ReadCall {
            target,
            tagged,
            arguments,
            body,
        } => {
            let kind = if *tagged { "tag-call" } else { "read-call" };
            write!(code, r#"["{kind}",{target},[{}],"#, arguments.join(",")).unwrap();
            write_site(sites, path, 3);
            child(body, code, sites, path, 0)?;
            code.push(']');
        }
    }
    Ok(())
}
