// Copyright Bret Taylor

//! Reconstruct access obligations and exact frames for bounded store paths.
use std::{ffi::OsString, io::Write, path::Path, process::ExitCode};

use super::{Check, NodeTag, ParameterSort, SubjectBuilder, bundle, sha256};
use crate::{
    ir::{Binary, Block, Callee, Element, Expr, ExprKind, Function, ScopeCheck, Stmt, Ty},
    package::Inputs,
    proof::{
        Comparison, Predicate, PrefixProjection, QuantifiedAction, QuantifiedBody, QuantifiedPlace,
        QuantifiedSequence, QuantifiedTerm, Term,
    },
};
use truss::digest::Digest;

type Formula = QuantifiedBody<Term, QuantifiedPlace>;
type QTerm = QuantifiedTerm<Term, QuantifiedPlace>;
type Sequence = QuantifiedSequence<Term, QuantifiedPlace>;
const OUTSIDE: &str = "function is outside the portable straight-line store fragment";

#[derive(Clone, PartialEq, Eq)]
enum Value {
    Parameter(usize),
    Literal(u64),
    Length,
    Add(Box<Value>, Box<Value>),
    Subtract(Box<Value>, Box<Value>),
    EntryCell(Box<Value>),
}

type Store = (Value, Value);

struct Window {
    first: Value,
    last: Value,
}

#[derive(Clone, Copy)]
struct CallArguments<'a> {
    scalars: &'a [Value],
    window: Option<&'a Window>,
}

#[derive(PartialEq, Eq)]
struct Guard {
    equality: bool,
    left: Value,
    right: Value,
}

#[derive(Clone)]
struct Projection<'a> {
    function: &'a Function,
    element: Element,
    locals: Vec<Option<Value>>,
    addresses: Vec<Value>,
    stores: Vec<Store>,
}

pub(crate) fn export(args: Vec<OsString>) -> Check<ExitCode> {
    let [package, name] = args.as_slice() else {
        return Err("expected a package path and a portable program function".into());
    };
    let name = name.to_str().ok_or("invalid portable program name")?;
    let loaded = Inputs::resolve(Path::new(package))?.load_checked_lock()?;
    let program = loaded.elaborate()?;
    crate::core_validate::validate(&program)?;
    let mut matches = program
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name == name && f.representation_scope.is_none());
    let (index, function) = matches.next().ok_or("unknown portable program function")?;
    if matches.next().is_some() {
        return Err("ambiguous portable program function".into());
    }
    let bytes = if super::loops::contains_loop(function) {
        super::loops::project(function, &loaded)?
    } else {
        Projection::new(function)?.subject(
            (loaded.source_id, loaded.lock_id),
            &program.functions,
            index,
        )?
    };
    std::io::stdout()
        .lock()
        .write_all(&bytes)
        .map_err(|error| error.to_string())?;
    Ok(ExitCode::SUCCESS)
}

/// Project a complete body and its access obligations in the package profile.
/// Imported calls and loops require a separate proof rule before admission.
pub(crate) fn package_store_subject(
    identities: (Digest, Digest),
    functions: &[Function],
    index: usize,
) -> Check<Vec<u8>> {
    let function = &functions[index];
    if !function.calls.is_empty()
        || super::loops::contains_loop(function)
        || terminal_if(&function.body, function.result).is_some()
    {
        return Err(OUTSIDE.into());
    }
    Projection::new(function)?.subject(identities, functions, index)
}

impl<'a> Projection<'a> {
    fn new(function: &'a Function) -> Check<Self> {
        let Some(Ty::Slice {
            element: element @ Element::Unsigned(8 | 64),
            mutable: true,
        }) = function.locals.first().copied()
        else {
            return Err(OUTSIDE.into());
        };
        if function.parameters == 0
            || function.host_io
            || function.borrowed_result.is_some()
            || function.proof.writes != [0]
            || function.reads.iter().any(|&slot| slot != 0)
            || !function.proof.terminates
            || !function.proof.no_trap
        {
            return Err(OUTSIDE.into());
        }
        let mut locals = vec![None; function.locals.len()];
        for (slot, value) in locals
            .iter_mut()
            .enumerate()
            .take(function.parameters)
            .skip(1)
        {
            word_sort(function.locals[slot])?;
            *value = Some(Value::Parameter(slot));
        }
        Ok(Self {
            function,
            element,
            locals,
            addresses: Vec::new(),
            stores: Vec::new(),
        })
    }

    fn subject(
        mut self,
        (source_id, lock_id): (Digest, Digest),
        functions: &'a [Function],
        index: usize,
    ) -> Check<Vec<u8>> {
        let body = &self.function.body;
        let (slot, ensures) = self.function.proof.ensures.as_ref().ok_or(OUTSIDE)?;
        let mut target = None;
        let mut shifted = false;
        let roots = if !self.function.calls.is_empty() {
            let (callee, window, roots) = self.call_roots(functions, index, *slot, ensures)?;
            target = Some(callee);
            shifted = window;
            roots
        } else if let Some((prefix, conditional)) = terminal_if(body, self.function.result) {
            self.branch_roots(prefix, conditional, *slot, ensures)?
        } else {
            let returned = self.walk(body, false)?;
            self.check_contract(returned, *slot, ensures)?;
            if self.stores.is_empty() {
                return Err("portable program write frame differs from its contract".into());
            }
            self.addresses
                .iter()
                .map(|index| self.root(index, None))
                .collect::<Check<Vec<_>>>()?
        };
        let mut seal = if shifted {
            b"truss-portable-subview-call-v1\0".to_vec()
        } else if target.is_some() {
            b"truss-portable-store-call-v1\0".to_vec()
        } else {
            b"truss-portable-store-v1\0".to_vec()
        };
        seal.extend_from_slice(source_id.as_bytes());
        seal.extend_from_slice(lock_id.as_bytes());
        if let Some(callee) = target {
            for name in [self.function.name.as_str(), callee] {
                seal.extend_from_slice(
                    &u16::try_from(name.len())
                        .map_err(|_| OUTSIDE)?
                        .to_le_bytes(),
                );
                seal.extend_from_slice(name.as_bytes());
            }
        } else {
            seal.extend_from_slice(self.function.name.as_bytes());
        }
        bundle::encode(sha256(&seal).as_bytes(), &roots)
    }

    fn call_roots(
        &mut self,
        functions: &'a [Function],
        index: usize,
        result_slot: usize,
        ensures: &Predicate,
    ) -> Check<(&'a str, bool, Vec<Vec<u8>>)> {
        let (prefix, value) =
            terminal_expression(&self.function.body, self.function.result).ok_or(OUTSIDE)?;
        let ExprKind::Call {
            callee: Callee::Function(target),
            args,
        } = &value.kind
        else {
            return Err(OUTSIDE.into());
        };
        let callee = functions.get(*target).ok_or(OUTSIDE)?;
        if *target >= index
            || self.function.calls != [*target]
            || callee.representation_scope.is_some()
            || callee.provider_specialization.is_some()
            || !callee.calls.is_empty()
            || callee.result != self.function.result
        {
            return Err(OUTSIDE.into());
        }
        let [view, arguments @ ..] = args.as_slice() else {
            return Err(OUTSIDE.into());
        };
        if callee.locals.first() != self.function.locals.first()
            || arguments.len() + 1 != callee.parameters
        {
            return Err(OUTSIDE.into());
        }
        for statement in prefix {
            if !matches!(statement, Stmt::Set(_, expr) if scalar_operand(expr))
                && !matches!(statement, Stmt::ScopeCheck(ScopeCheck::EndLoans))
            {
                return Err(OUTSIDE.into());
            }
            self.step(statement)?;
        }
        let window = self.call_window(view)?;
        let actuals = arguments
            .iter()
            .map(|arg| {
                if !scalar_operand(arg) {
                    return Err(OUTSIDE.into());
                }
                self.value(arg)
            })
            .collect::<Check<Vec<_>>>()?;
        let mut helper = Projection::new(callee)?;
        let returned = helper.walk(&callee.body, false)?;
        let (slot, postcondition) = callee.proof.ensures.as_ref().ok_or(OUTSIDE)?;
        helper.check_contract(returned.clone(), *slot, postcondition)?;
        if helper.stores.is_empty() {
            return Err("portable program write frame differs from its contract".into());
        }
        // The wrapper makes no earlier memory access or write. Its entry
        // image is therefore the callee's exact call-entry image.
        self.stores = helper
            .stores
            .iter()
            .map(|(index, value)| {
                Ok((
                    rebase(actual_value(index, &actuals)?, window.as_ref()),
                    actual_value(value, &actuals)?,
                ))
            })
            .collect::<Check<_>>()?;
        let returned = returned
            .as_ref()
            .map(|value| {
                let value = actual_value(value, &actuals)?;
                Ok::<_, String>(match value {
                    Value::EntryCell(index) => {
                        Value::EntryCell(Box::new(rebase(*index, window.as_ref())))
                    }
                    other => other,
                })
            })
            .transpose()?;
        self.check_contract(returned, result_slot, ensures)?;
        let mut roots = helper
            .addresses
            .iter()
            .map(|index| helper.root(index, None))
            .collect::<Check<Vec<_>>>()?;
        if let Some(window) = &window {
            for (first, last) in [
                (&window.first, &window.last),
                (&window.last, &Value::Length),
            ] {
                let (mut builder, premises) = self.builder()?;
                let first = integer(&mut builder, first)?;
                let last = integer(&mut builder, last)?;
                let goal = builder.node(NodeTag::LessEqual, first, last)?;
                roots.push(builder.finish(&premises, goal)?);
            }
        }
        let arguments = CallArguments {
            scalars: &actuals,
            window: window.as_ref(),
        };
        for requirement in &callee.proof.requires {
            let (mut builder, premises) = self.builder()?;
            let goal = helper.premise(&mut builder, requirement, Some(arguments))?;
            roots.push(builder.finish(&premises, goal)?);
        }
        Ok((&callee.name, window.is_some(), roots))
    }

    fn call_window(&mut self, view: &Expr) -> Check<Option<Window>> {
        let primary = |expr| {
            self.view(expr) || matches!(&expr.kind, ExprKind::Borrow(base) if self.view(base))
        };
        if primary(view) {
            return Ok(None);
        }
        let ExprKind::Subslice { base, start, end } = &view.kind else {
            return Err(OUTSIDE.into());
        };
        if !primary(base) {
            return Err(OUTSIDE.into());
        }
        Ok(Some(Window {
            first: self.address(start)?,
            last: self.address(end)?,
        }))
    }

    fn check_contract(
        &self,
        returned: Option<Value>,
        slot: usize,
        ensures: &Predicate,
    ) -> Check<()> {
        let frame = match (returned, ensures) {
            (None, frame) if self.function.result == Ty::Unit => frame,
            (Some(value), Predicate::And(a, b)) if self.result_matches(a, slot, &value) => b,
            (Some(value), Predicate::And(a, b)) if self.result_matches(b, slot, &value) => a,
            _ => return Err("portable program result differs from its contract".into()),
        };
        if !self.frame_matches(frame) {
            return Err("portable program write frame differs from its contract".into());
        }
        Ok(())
    }

    fn branch_roots(
        &mut self,
        prefix: &[Stmt],
        conditional: &Expr,
        slot: usize,
        ensures: &Predicate,
    ) -> Check<Vec<Vec<u8>>> {
        let ExprKind::If {
            condition,
            then_body,
            else_body: Some(else_body),
        } = &conditional.kind
        else {
            return Err(OUTSIDE.into());
        };
        for statement in prefix {
            self.step(statement)?;
        }
        let guard = self.guard(condition)?;
        let Predicate::Conditional {
            condition,
            then_predicate,
            else_predicate,
        } = ensures
        else {
            return Err("portable program write frame differs from its contract".into());
        };
        if self.declared_guard(condition).as_ref() != Some(&guard) {
            return Err("portable program write frame differs from its contract".into());
        }
        let shared = self.addresses.len();
        let mut roots = self
            .addresses
            .iter()
            .map(|index| self.root(index, None))
            .collect::<Check<Vec<_>>>()?;
        let mut writes = false;
        for (arm, contract, selected) in [
            (then_body, then_predicate, true),
            (else_body, else_predicate, false),
        ] {
            let mut path = self.clone();
            let returned = path.walk(arm, true)?;
            path.check_contract(returned, slot, contract)?;
            writes |= !path.stores.is_empty();
            for index in &path.addresses[shared..] {
                roots.push(self.root(index, Some((&guard, selected)))?);
            }
        }
        if !writes {
            return Err("portable program write frame differs from its contract".into());
        }
        Ok(roots)
    }

    fn guard(&mut self, condition: &Expr) -> Check<Guard> {
        let ExprKind::Binary {
            op: op @ (Binary::Equal | Binary::NotEqual),
            left,
            right,
            ..
        } = &condition.kind
        else {
            return Err(OUTSIDE.into());
        };
        let mut operand = |value: &Expr| -> Check<Value> {
            match value.kind {
                ExprKind::Local(_) | ExprKind::Number(_) => match self.value(value)? {
                    value @ (Value::Parameter(_) | Value::Literal(_)) => Ok(value),
                    _ => Err(OUTSIDE.into()),
                },
                _ => Err(OUTSIDE.into()),
            }
        };
        Ok(Guard {
            equality: *op == Binary::Equal,
            left: operand(left)?,
            right: operand(right)?,
        })
    }

    fn declared_guard(&self, condition: &Predicate) -> Option<Guard> {
        let Predicate::Compare(op @ (Comparison::Equal | Comparison::NotEqual), left, right) =
            condition
        else {
            return None;
        };
        Some(Guard {
            equality: *op == Comparison::Equal,
            left: self.observation(left, false)?,
            right: self.observation(right, false)?,
        })
    }

    fn walk(&mut self, block: &Block, arm: bool) -> Check<Option<Value>> {
        let mut statements = block.statements.iter().peekable();
        while let Some(statement) = statements.next() {
            if let Stmt::Return(value) = statement
                && !arm
                && statements.peek().is_none()
                && block.tail.is_none()
            {
                return self.result(value);
            }
            self.step(statement)?;
        }
        block
            .tail
            .as_deref()
            .map_or(Ok(None), |value| self.result(value))
    }

    fn step(&mut self, statement: &Stmt) -> Check<()> {
        match statement {
            Stmt::Set(slot, value) if *slot >= self.function.parameters => {
                self.locals[*slot] = Some(self.value(value)?)
            }
            Stmt::Store { base, index, value } if self.view(base) => {
                let index = self.address(index)?;
                let value = self.value(value)?;
                self.addresses.push(index.clone());
                self.stores.push((index, value));
            }
            Stmt::ScopeCheck(ScopeCheck::EndLoans) => {}
            _ => return Err(OUTSIDE.into()),
        }
        Ok(())
    }

    fn view(&self, expr: &Expr) -> bool {
        expr.ty == self.function.locals[0] && matches!(expr.kind, ExprKind::Local(0))
    }

    fn address(&mut self, expr: &Expr) -> Check<Value> {
        if expr.ty != Ty::Unsigned(64)
            || !matches!(expr.kind, ExprKind::Number(_) | ExprKind::Local(_))
        {
            return Err(OUTSIDE.into());
        }
        let value = self.value(expr)?;
        if matches!(value, Value::EntryCell(_)) {
            return Err(OUTSIDE.into());
        }
        Ok(value)
    }

    fn value(&mut self, expr: &Expr) -> Check<Value> {
        word_sort(expr.ty)?;
        match &expr.kind {
            ExprKind::Local(slot) => self.locals[*slot].clone().ok_or(OUTSIDE.into()),
            ExprKind::Number(value) => Ok(Value::Literal(*value)),
            ExprKind::Index { base, index, .. } if self.view(base) => {
                let index = self.address(index)?;
                self.addresses.push(index.clone());
                match self.stores.last() {
                    None => Ok(Value::EntryCell(Box::new(index))),
                    Some((written, value)) if index == *written => Ok(value.clone()),
                    _ => Err(OUTSIDE.into()),
                }
            }
            _ => Err(OUTSIDE.into()),
        }
    }

    fn result(&mut self, expr: &Expr) -> Check<Option<Value>> {
        if matches!(expr.kind, ExprKind::Unit) {
            Ok(None)
        } else {
            self.value(expr).map(Some)
        }
    }

    fn result_matches(&self, predicate: &Predicate, slot: usize, value: &Value) -> bool {
        let Predicate::Compare(Comparison::Equal, Term::Local(result), declared) = predicate else {
            return false;
        };
        *result == slot && self.observation(declared, false).as_ref() == Some(value)
    }

    fn observation(&self, term: &Term, old: bool) -> Option<Value> {
        match term {
            Term::Local(slot) if *slot > 0 && *slot < self.function.parameters => {
                Some(Value::Parameter(*slot))
            }
            Term::Constant(value) => u64::try_from(*value).ok().map(Value::Literal),
            Term::Length(0) => Some(Value::Length),
            Term::Add(left, right) => Some(Value::Add(
                Box::new(self.observation(left, old)?),
                Box::new(self.observation(right, old)?),
            )),
            Term::Subtract(left, right) => Some(Value::Subtract(
                Box::new(self.observation(left, old)?),
                Box::new(self.observation(right, old)?),
            )),
            Term::Old(term) if !old => self.observation(term, true),
            Term::Index {
                local: 0,
                index,
                ty,
            } if old && *ty == self.element.ty() => {
                Some(Value::EntryCell(Box::new(self.observation(index, true)?)))
            }
            Term::EntryIndex {
                storage: None,
                local: 0,
                index,
                projection: PrefixProjection::Integer(ty),
            } if *ty == self.element.ty() => {
                Some(Value::EntryCell(Box::new(self.observation(index, true)?)))
            }
            _ => None,
        }
    }

    fn image_index(&self, term: &QTerm) -> Option<Value> {
        match term {
            QTerm::Free(term) => self.observation(term, false),
            QTerm::Add(left, right) => Some(Value::Add(
                Box::new(self.image_index(left)?),
                Box::new(self.image_index(right)?),
            )),
            QTerm::Subtract(left, right) => Some(Value::Subtract(
                Box::new(self.image_index(left)?),
                Box::new(self.image_index(right)?),
            )),
            _ => None,
        }
    }

    fn frame_matches(&self, frame: &Predicate) -> bool {
        let Predicate::Quantified(claim) = frame else {
            return false;
        };
        if !matches!(claim.action, QuantifiedAction::Claim) {
            return false;
        }
        let Formula::And(lengths, points) = &claim.formula else {
            return false;
        };
        let Formula::Compare(
            Comparison::Equal,
            QTerm::SequenceLength(before),
            QTerm::SequenceLength(after),
        ) = lengths.as_ref()
        else {
            return false;
        };
        let Formula::Quantify {
            existential: false,
            extent: QTerm::SequenceLength(extent),
            body,
        } = points.as_ref()
        else {
            return false;
        };
        let Formula::Compare(Comparison::Equal, left, right) = body.as_ref() else {
            return false;
        };
        self.image(before) == Some((true, Vec::new()))
            && self.image(extent) == Some((true, Vec::new()))
            && self.point(left) == Some((true, Vec::new()))
            && self
                .image(after)
                .is_some_and(|(current, stores)| !current && stores == self.stores)
            && self
                .point(right)
                .is_some_and(|(current, stores)| !current && stores == self.stores)
    }

    fn point(&self, term: &QTerm) -> Option<(bool, Vec<Store>)> {
        match term {
            QTerm::Read {
                sequence,
                index,
                ty,
                projection: None,
            } if matches!(index.as_ref(), QTerm::Bound(0)) && *ty == self.element.ty() => self
                .view_image(sequence)
                .map(|current| (current, Vec::new())),
            QTerm::SequenceRead {
                sequence,
                index,
                ty,
                projection: None,
            } if matches!(index.as_ref(), QTerm::Bound(0)) && *ty == self.element.ty() => {
                self.image(sequence)
            }
            _ => None,
        }
    }

    fn view_image(&self, place: &QuantifiedPlace) -> Option<bool> {
        (place.local == 0 && place.field.is_none() && place.element == self.element)
            .then_some(!place.old)
    }

    fn image(&self, sequence: &Sequence) -> Option<(bool, Vec<Store>)> {
        match sequence {
            Sequence::View { place, element } if *element == self.element => {
                self.view_image(place).map(|current| (current, Vec::new()))
            }
            Sequence::Update {
                sequence,
                index,
                value,
            } => {
                let (current, mut stores) = self.image(sequence)?;
                let QTerm::Free(value) = value.as_ref() else {
                    return None;
                };
                stores.push((self.image_index(index)?, self.observation(value, false)?));
                Some((current, stores))
            }
            _ => None,
        }
    }

    fn root(&self, index: &Value, selected: Option<(&Guard, bool)>) -> Check<Vec<u8>> {
        let (mut builder, mut premises) = self.builder()?;
        if let Some((guard, selected)) = selected {
            let left = integer(&mut builder, &guard.left)?;
            let right = integer(&mut builder, &guard.right)?;
            let rule = if guard.equality == selected {
                NodeTag::Equal
            } else {
                NodeTag::NotEqual
            };
            premises.push(builder.node(rule, left, right)?);
        }
        let index = integer(&mut builder, index)?;
        let length = builder.node(NodeTag::Length, 0, 0)?;
        let bound = builder.node(NodeTag::Less, index, length)?;
        builder.finish(&premises, bound)
    }

    fn builder(&self) -> Check<(SubjectBuilder, Vec<usize>)> {
        let mut parameters = vec![if self.element == Element::Unsigned(8) {
            ParameterSort::Bytes
        } else {
            ParameterSort::Words
        }];
        for &ty in &self.function.locals[1..self.function.parameters] {
            parameters.push(word_sort(ty)?);
        }
        let mut builder = SubjectBuilder::new(&parameters)?;
        let premises = self
            .function
            .proof
            .requires
            .iter()
            .map(|predicate| self.premise(&mut builder, predicate, None))
            .collect::<Check<Vec<_>>>()?;
        Ok((builder, premises))
    }

    fn premise(
        &self,
        builder: &mut SubjectBuilder,
        value: &Predicate,
        actuals: Option<CallArguments<'_>>,
    ) -> Check<usize> {
        match value {
            Predicate::And(a, b) => {
                let a = self.premise(builder, a, actuals)?;
                let b = self.premise(builder, b, actuals)?;
                builder.node(NodeTag::And, a, b)
            }
            Predicate::Compare(op, a, b) => {
                let (tag, first, second) = match op {
                    Comparison::Less => (NodeTag::Less, a, b),
                    Comparison::LessEqual => (NodeTag::LessEqual, a, b),
                    Comparison::Greater => (NodeTag::Less, b, a),
                    Comparison::GreaterEqual => (NodeTag::LessEqual, b, a),
                    Comparison::Equal => (NodeTag::Equal, a, b),
                    Comparison::NotEqual => (NodeTag::NotEqual, a, b),
                };
                let operand = |builder: &mut SubjectBuilder, term: &Term| {
                    let value = self.observation(term, false).ok_or(OUTSIDE)?;
                    if let Some(actuals) = actuals {
                        integer(builder, &actual_term(&value, actuals)?)
                    } else {
                        integer(builder, &value)
                    }
                };
                let a = operand(builder, first)?;
                let b = operand(builder, second)?;
                builder.node(tag, a, b)
            }
            _ => Err(OUTSIDE.into()),
        }
    }
}

fn terminal_if(body: &Block, result: Ty) -> Option<(&[Stmt], &Expr)> {
    let (prefix, value) = terminal_expression(body, result)?;
    matches!(value.kind, ExprKind::If { .. }).then_some((prefix, value))
}

fn terminal_expression(body: &Block, result: Ty) -> Option<(&[Stmt], &Expr)> {
    let mut statements = body.statements.as_slice();
    if let Some(tail) = body.tail.as_deref() {
        if result != Ty::Unit || !matches!(tail.kind, ExprKind::Unit) {
            return Some((statements, tail));
        }
    } else if result == Ty::Unit
        && let Some((Stmt::Return(value), prefix)) = statements.split_last()
        && matches!(value.kind, ExprKind::Unit)
    {
        // A final unit return uses the same typed join as an implicit one.
        statements = prefix;
    }
    if result == Ty::Unit {
        while let Some((last, prefix)) = statements.split_last() {
            if !matches!(last, Stmt::Eval(value) if matches!(value.kind, ExprKind::Unit))
                && !matches!(last, Stmt::ScopeCheck(ScopeCheck::EndLoans))
            {
                break;
            }
            statements = prefix;
        }
    }
    let (last, prefix) = statements.split_last()?;
    let value = match last {
        Stmt::Return(value) if body.tail.is_none() => value,
        Stmt::Eval(value) if result == Ty::Unit => value,
        _ => return None,
    };
    Some((prefix, value))
}

fn scalar_operand(value: &Expr) -> bool {
    matches!(value.kind, ExprKind::Local(_) | ExprKind::Number(_)) && word_sort(value.ty).is_ok()
}

fn actual_value(value: &Value, actuals: &[Value]) -> Check<Value> {
    match value {
        Value::Parameter(slot) => actuals.get(slot - 1).cloned().ok_or(OUTSIDE.into()),
        Value::Literal(_) => Ok(value.clone()),
        Value::EntryCell(index) => Ok(Value::EntryCell(Box::new(actual_value(index, actuals)?))),
        _ => Err(OUTSIDE.into()),
    }
}

fn actual_term(value: &Value, actuals: CallArguments<'_>) -> Check<Value> {
    match value {
        Value::Length => Ok(match actuals.window {
            None => Value::Length,
            Some(window) => Value::Subtract(
                Box::new(window.last.clone()),
                Box::new(window.first.clone()),
            ),
        }),
        Value::Add(left, right) => Ok(Value::Add(
            Box::new(actual_term(left, actuals)?),
            Box::new(actual_term(right, actuals)?),
        )),
        Value::Subtract(left, right) => Ok(Value::Subtract(
            Box::new(actual_term(left, actuals)?),
            Box::new(actual_term(right, actuals)?),
        )),
        _ => actual_value(value, actuals.scalars),
    }
}

fn rebase(relative: Value, window: Option<&Window>) -> Value {
    match window {
        None => relative,
        Some(window) => Value::Add(Box::new(window.first.clone()), Box::new(relative)),
    }
}

fn word_sort(ty: Ty) -> Check<ParameterSort> {
    match ty {
        Ty::Unsigned(8) => Ok(ParameterSort::UInt8),
        Ty::Unsigned(16) => Ok(ParameterSort::UInt16),
        Ty::Unsigned(32) => Ok(ParameterSort::UInt32),
        Ty::Unsigned(64) => Ok(ParameterSort::UInt64),
        _ => Err(OUTSIDE.into()),
    }
}

fn integer(builder: &mut SubjectBuilder, value: &Value) -> Check<usize> {
    match value {
        Value::Parameter(slot) => builder.node(NodeTag::Parameter, *slot, 0),
        Value::Literal(value) => builder.node(
            NodeTag::Literal,
            usize::from(u16::try_from(*value).map_err(|_| OUTSIDE)?),
            0,
        ),
        Value::Length => builder.node(NodeTag::Length, 0, 0),
        Value::Add(left, right) | Value::Subtract(left, right) => {
            let operator = if matches!(value, Value::Add(..)) {
                NodeTag::Add
            } else {
                NodeTag::Subtract
            };
            let left = integer(builder, left)?;
            let right = integer(builder, right)?;
            builder.node(operator, left, right)
        }
        Value::EntryCell(_) => Err(OUTSIDE.into()),
    }
}
