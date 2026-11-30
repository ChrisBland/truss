// Copyright Bret Taylor

//! Check the bootstrap source subset with affine symbolic values and interval facts.
//! The checker validates all types before proving safety on each reachable path.

use std::{cell::Cell, collections::BTreeMap};

use crate::syntax::{
    Block, Contract, Effect, Expr, Function, Implementation, Op, Pattern, Statement, Type,
};

type Check<T> = Result<T, String>;

const MAX_EVALUATIONS: usize = 16_384;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Symbol {
    Length,
    Byte(u64),
}

#[derive(Clone, Copy, Debug)]
struct Interval {
    min: i128,
    max: i128,
}

const WORD: Interval = Interval {
    min: 0,
    max: u64::MAX as i128,
};
const BYTE: Interval = Interval {
    min: 0,
    max: u8::MAX as i128,
};

#[derive(Clone, Debug, Eq, PartialEq)]
struct Affine {
    offset: i128,
    terms: BTreeMap<Symbol, i128>,
}

fn arithmetic_overflow() -> String {
    "proof expression exceeds the bootstrap verifier's arithmetic range".into()
}

impl Affine {
    fn constant(offset: i128) -> Self {
        Self {
            offset,
            terms: BTreeMap::new(),
        }
    }

    fn variable(symbol: Symbol) -> Self {
        Self {
            offset: 0,
            terms: BTreeMap::from([(symbol, 1)]),
        }
    }

    fn scale(mut self, factor: i128) -> Check<Self> {
        self.offset = self
            .offset
            .checked_mul(factor)
            .ok_or_else(arithmetic_overflow)?;
        for coefficient in self.terms.values_mut() {
            *coefficient = coefficient
                .checked_mul(factor)
                .ok_or_else(arithmetic_overflow)?;
        }
        self.terms.retain(|_, coefficient| *coefficient != 0);
        Ok(self)
    }

    fn add(mut self, other: Self) -> Check<Self> {
        self.offset = self
            .offset
            .checked_add(other.offset)
            .ok_or_else(arithmetic_overflow)?;
        for (symbol, coefficient) in other.terms {
            let current = self.terms.entry(symbol).or_default();
            *current = current
                .checked_add(coefficient)
                .ok_or_else(arithmetic_overflow)?;
        }
        self.terms.retain(|_, coefficient| *coefficient != 0);
        Ok(self)
    }

    fn subtract(self, other: Self) -> Check<Self> {
        self.add(other.scale(-1)?)
    }

    fn multiply(self, other: Self) -> Check<Self> {
        if self.terms.is_empty() {
            other.scale(self.offset)
        } else if other.terms.is_empty() {
            self.scale(other.offset)
        } else {
            Err("bootstrap proofs support multiplication by constants".into())
        }
    }

    fn bounds(&self, state: &State) -> Check<Interval> {
        let mut bounds = Interval {
            min: self.offset,
            max: self.offset,
        };
        for (&symbol, &coefficient) in &self.terms {
            let domain = state.domain(symbol);
            let (min, max) = if coefficient >= 0 {
                (domain.min, domain.max)
            } else {
                (domain.max, domain.min)
            };
            bounds.min = bounds
                .min
                .checked_add(
                    coefficient
                        .checked_mul(min)
                        .ok_or_else(arithmetic_overflow)?,
                )
                .ok_or_else(arithmetic_overflow)?;
            bounds.max = bounds
                .max
                .checked_add(
                    coefficient
                        .checked_mul(max)
                        .ok_or_else(arithmetic_overflow)?,
                )
                .ok_or_else(arithmetic_overflow)?;
        }
        Ok(bounds)
    }
}

#[derive(Clone)]
enum Sequence {
    Input,
    Array(Vec<Affine>),
}

impl Sequence {
    fn len(&self) -> Affine {
        match self {
            Self::Input => Affine::variable(Symbol::Length),
            Self::Array(bytes) => Affine::constant(bytes.len() as i128),
        }
    }
}

#[derive(Clone)]
enum Value {
    Number(Type, Affine),
    Bool(Condition),
    Array(Vec<Affine>),
    Slice(Sequence),
    Success(Affine),
    Error,
    Unit,
}

fn slice_type() -> Type {
    Type::Ref(Box::new(Type::Slice(Box::new(Type::UInt8))))
}

fn numeric_limit(ty: &Type) -> Option<i128> {
    match ty {
        Type::UInt8 => Some(u8::MAX as i128),
        Type::UInt16 => Some(u16::MAX as i128),
        Type::UnsignedWord => Some(WORD.max),
        _ => None,
    }
}

fn numeric_type(ty: &Type) -> bool {
    numeric_limit(ty).is_some() || *ty == Type::Natural
}

impl Value {
    fn ty(&self, contract: &Spec<'_>) -> Option<Type> {
        Some(match self {
            Self::Number(ty, _) => ty.clone(),
            Self::Bool(_) => Type::Bool,
            Self::Array(bytes) => Type::Array(Box::new(Type::UInt8), bytes.len()),
            Self::Slice(_) => slice_type(),
            Self::Success(_) | Self::Error => contract.result_type(),
            Self::Unit => return None,
        })
    }

    fn number(self) -> Check<(Type, Affine)> {
        match self {
            Self::Number(ty, value) => Ok((ty, value)),
            _ => Err("expected a numeric expression".into()),
        }
    }

    fn condition(self) -> Check<Condition> {
        match self {
            Self::Bool(value) => Ok(value),
            _ => Err("expected a Bool condition".into()),
        }
    }

    fn slice(self) -> Check<Sequence> {
        match self {
            Self::Slice(slice) => Ok(slice),
            _ => Err("expected a borrowed byte slice".into()),
        }
    }
}

#[derive(Clone, Default)]
struct State {
    variables: BTreeMap<String, Value>,
    domains: BTreeMap<Symbol, Interval>,
}

impl State {
    fn domain(&self, symbol: Symbol) -> Interval {
        self.domains.get(&symbol).copied().unwrap_or(match symbol {
            Symbol::Length => WORD,
            Symbol::Byte(_) => BYTE,
        })
    }

    fn bind(&mut self, name: &str, value: Value) -> Check<()> {
        if matches!(
            name,
            "result" | "Success" | "Error" | "to_natural" | "UInt8" | "UInt16" | "UnsignedWord"
        ) || self.variables.contains_key(name)
        {
            return Err(format!("unsupported binding or shadowed name: {name}"));
        }
        self.variables.insert(name.to_owned(), value);
        Ok(())
    }
}

#[derive(Clone)]
enum Condition {
    Constant(bool),
    Compare(Op, Affine),
    Unknown,
}

fn negate(op: Op) -> Op {
    match op {
        Op::Equal => Op::NotEqual,
        Op::NotEqual => Op::Equal,
        Op::Less => Op::GreaterEqual,
        Op::LessEqual => Op::Greater,
        Op::Greater => Op::LessEqual,
        Op::GreaterEqual => Op::Less,
        _ => unreachable!("condition must be a comparison"),
    }
}

fn compare(op: Op, bounds: Interval) -> bool {
    match op {
        Op::Equal => bounds.min == 0 && bounds.max == 0,
        Op::NotEqual => bounds.max < 0 || bounds.min > 0,
        Op::Less => bounds.max < 0,
        Op::LessEqual => bounds.max <= 0,
        Op::Greater => bounds.min > 0,
        Op::GreaterEqual => bounds.min >= 0,
        _ => unreachable!("condition must be a comparison"),
    }
}

impl Condition {
    fn prove(&self, state: &State, truth: bool) -> Check<bool> {
        match self {
            Self::Constant(value) => Ok(*value == truth),
            Self::Unknown => Ok(false),
            Self::Compare(op, difference) => Ok(compare(
                if truth { *op } else { negate(*op) },
                difference.bounds(state)?,
            )),
        }
    }

    fn branch(&self, mut state: State, truth: bool, checking_paths: bool) -> Check<Option<State>> {
        if !checking_paths {
            return Ok(Some(state));
        }
        if self.prove(&state, !truth)? {
            return Ok(None);
        }
        if let Self::Compare(op, difference) = self {
            let mut op = if truth { *op } else { negate(*op) };
            if let Some((&symbol, &coefficient)) = difference.terms.first_key_value()
                && difference.terms.len() == 1
                && (coefficient == 1 || coefficient == -1)
            {
                let mut domain = state.domain(symbol);
                // All symbols range over unsigned machine integers.
                let pivot = if coefficient == 1 {
                    difference.offset.saturating_neg()
                } else {
                    op = match op {
                        Op::Less => Op::Greater,
                        Op::LessEqual => Op::GreaterEqual,
                        Op::Greater => Op::Less,
                        Op::GreaterEqual => Op::LessEqual,
                        _ => op,
                    };
                    difference.offset
                };
                match op {
                    Op::Equal => {
                        domain.min = domain.min.max(pivot);
                        domain.max = domain.max.min(pivot);
                    }
                    Op::Less => domain.max = domain.max.min(pivot.saturating_sub(1)),
                    Op::LessEqual => domain.max = domain.max.min(pivot),
                    Op::Greater => domain.min = domain.min.max(pivot.saturating_add(1)),
                    Op::GreaterEqual => domain.min = domain.min.max(pivot),
                    Op::NotEqual if domain.min == pivot => domain.min += 1,
                    Op::NotEqual if domain.max == pivot => domain.max -= 1,
                    Op::NotEqual => {}
                    _ => unreachable!("condition must be a comparison"),
                }
                if domain.min > domain.max {
                    return Ok(None);
                }
                state.domains.insert(symbol, domain);
            }
        }
        Ok(Some(state))
    }
}

struct Spec<'a> {
    contract: &'a str,
    parameter: &'a str,
    error_type: &'a str,
    error_tag: &'a str,
    header_size: u64,
    success: &'a Expr,
}

fn tail_only(block: &Block) -> Option<&Expr> {
    if block.statements.is_empty() {
        return block.tail.as_deref();
    }
    None
}

fn error_call(expr: &Expr, tag: &str) -> bool {
    matches!(expr, Expr::Call { path, type_arguments, args, .. }
        if type_arguments.is_empty() && path == &["Error"] && matches!(args.as_slice(), [Expr::Name(name)] if name == tag))
}

fn is_name(expr: &Expr, name: &str) -> bool {
    matches!(expr, Expr::Name(actual) if actual == name)
}

fn supported_result() -> Type {
    Type::Result(
        Box::new(Type::UInt16),
        Box::new(Type::Named("ParseError".into())),
    )
}

impl<'a> Spec<'a> {
    fn extract(contract: &'a Contract) -> Check<Self> {
        let shape_error = || {
            "unsupported read contract postcondition: expected a length guard with an error result and an exact UInt16 success value".to_owned()
        };
        let ([enumeration], [function]) =
            (contract.enums.as_slice(), contract.functions.as_slice())
        else {
            return Err("bootstrap contracts require one result enum and one read function".into());
        };
        let [tag] = enumeration.variants.as_slice() else {
            return Err("bootstrap contracts require exactly one error variant".into());
        };
        let [parameter] = function.params.as_slice() else {
            return Err("read requires one borrowed byte slice".into());
        };
        if function.name != "read"
            || parameter.ty != slice_type()
            || function.result != supported_result()
            || enumeration.name != "ParseError"
            || !function.imports.is_empty()
            || function.body.is_some()
            || !function.terminates
            || !function.requires.is_empty()
            || !read_effect(function)?
        {
            return Err("expected a terminating read(&Slice<UInt8>) -> Result<UInt16, ParseError> contract with a read effect".into());
        }

        let Some(Expr::If {
            condition,
            then_block,
            else_block: Some(else_block),
        }) = &function.ensures
        else {
            return Err(shape_error());
        };
        let Expr::Binary(Op::Less, lhs, rhs, ..) = condition.as_ref() else {
            return Err(shape_error());
        };
        let Expr::Number(header_size) = rhs.as_ref() else {
            return Err(shape_error());
        };
        if !matches!(lhs.as_ref(), Expr::Length(value) if is_name(value, &parameter.name)) {
            return Err(shape_error());
        }
        let Some(Expr::Binary(Op::Equal, lhs, rhs, ..)) = tail_only(then_block) else {
            return Err(shape_error());
        };
        if !is_name(lhs, "result") || !error_call(rhs, tag) {
            return Err(shape_error());
        }
        let Some(Expr::Match { value, arms }) = tail_only(else_block) else {
            return Err(shape_error());
        };
        if !is_name(value, "result") {
            return Err(shape_error());
        }
        let ((binder, success), error) = result_arms(arms)?;
        if tail_only(error) != Some(&Expr::Bool(false))
            || binder == parameter.name
            || binder == "result"
        {
            return Err(shape_error());
        }
        let Some(Expr::Binary(Op::Equal, lhs, rhs, ..)) = tail_only(success) else {
            return Err(shape_error());
        };
        let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = lhs.as_ref()
        else {
            return Err(shape_error());
        };
        if !type_arguments.is_empty()
            || path != &["to_natural"]
            || !matches!(args.as_slice(), [value] if is_name(value, binder))
        {
            return Err(shape_error());
        }
        Ok(Self {
            contract: &contract.name,
            parameter: &parameter.name,
            error_type: &enumeration.name,
            error_tag: tag,
            header_size: *header_size,
            success: rhs,
        })
    }

    fn result_type(&self) -> Type {
        Type::Result(
            Box::new(Type::UInt16),
            Box::new(Type::Named(self.error_type.into())),
        )
    }

    fn truncated(&self, sequence: &Sequence) -> Check<Condition> {
        let difference = sequence
            .len()
            .subtract(Affine::constant(self.header_size as i128))?;
        Ok(Condition::Compare(Op::Less, difference))
    }
}

fn read_effect(function: &Function) -> Check<bool> {
    match (function.effects.as_slice(), function.params.as_slice()) {
        ([], _) => Ok(false),
        ([Effect::Read(target)], [parameter])
            if target == &parameter.name && parameter.ty == slice_type() =>
        {
            Ok(true)
        }
        _ => Err(format!(
            "unsupported effect declaration on {}",
            function.name
        )),
    }
}

fn result_arms(arms: &[(Pattern, Block)]) -> Check<((&str, &Block), &Block)> {
    if let [
        (Pattern::Success(name), success),
        (Pattern::Error(None), error),
    ]
    | [
        (Pattern::Error(None), error),
        (Pattern::Success(name), success),
    ] = arms
    {
        return Ok(((name, success), error));
    }
    Err("expected one Success binding and one Error(_) match arm".into())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Program,
    Logic,
}

struct Context<'a> {
    spec: &'a Spec<'a>,
    helpers: &'a BTreeMap<&'a str, bool>,
    import: Option<&'a str>,
    reads_input: bool,
    checking_paths: bool,
    function_result: &'a Type,
    remaining_evaluations: &'a Cell<usize>,
}

struct Outcome {
    state: State,
    value: Value,
    returned: bool,
}

impl Outcome {
    fn value(state: State, value: Value) -> Self {
        Self {
            state,
            value,
            returned: false,
        }
    }

    fn expression(self) -> Check<(State, Value)> {
        if self.returned {
            return Err("return inside an expression operand is unsupported".into());
        }
        Ok((self.state, self.value))
    }
}

impl Context<'_> {
    fn require_read(&self, sequence: &Sequence) -> Check<()> {
        if matches!(sequence, Sequence::Input) && !self.reads_input {
            return Err("reading an input slice requires a declared read effect".into());
        }
        Ok(())
    }

    fn number(&self, state: &State, ty: Type, value: Affine) -> Check<Value> {
        if self.checking_paths {
            let bounds = value.bounds(state)?;
            if bounds.min < 0 || numeric_limit(&ty).is_some_and(|max| bounds.max > max) {
                return Err(format!(
                    "cannot prove arithmetic or conversion fits {ty:?} (value bounds {}..={})",
                    bounds.min, bounds.max
                ));
            }
        }
        Ok(Value::Number(ty, value))
    }

    fn block(
        &self,
        block: &Block,
        state: State,
        expected: Option<&Type>,
        phase: Phase,
    ) -> Check<Vec<Outcome>> {
        let initial_variables = state.variables.clone();
        let mut active = vec![state];
        let mut results = Vec::new();
        for (index, statement) in block.statements.iter().enumerate() {
            let mut next = Vec::new();
            for state in active {
                match statement {
                    Statement::Let { name, ty, value } if phase == Phase::Program => {
                        if ty.as_ref().is_some_and(|ty| !valid_local_type(ty)) {
                            return Err(format!("unsupported local type for {name}"));
                        }
                        for result in self.eval(value, state, ty.as_ref(), phase)? {
                            let (mut state, evaluated) = result.expression()?;
                            match &evaluated {
                                Value::Unit => {
                                    return Err(format!("initializer for {name} requires a value"));
                                }
                                Value::Slice(_) => {
                                    return Err("borrowed slices must be used directly".into());
                                }
                                Value::Array(_) if !matches!(value, Expr::Array(_)) => {
                                    return Err(
                                        "initialize a local byte array with an array literal"
                                            .into(),
                                    );
                                }
                                _ => {}
                            }
                            state.bind(name, evaluated)?;
                            next.push(state);
                        }
                    }
                    Statement::Assert(expression) if phase == Phase::Program => {
                        for result in
                            self.eval(expression, state, Some(&Type::Bool), Phase::Logic)?
                        {
                            let (state, value) = result.expression()?;
                            if self.checking_paths {
                                let condition = value.condition()?;
                                if !condition.prove(&state, true)? {
                                    let detail = match condition {
                                        Condition::Constant(false) => {
                                            " (condition is false)".into()
                                        }
                                        Condition::Compare(_, difference) => {
                                            let bounds = difference.bounds(&state)?;
                                            format!(
                                                " (left minus right ranges from {} to {})",
                                                bounds.min, bounds.max
                                            )
                                        }
                                        _ => String::new(),
                                    };
                                    return Err(format!(
                                        "proof assertion is not established on every reachable path{detail}"
                                    ));
                                }
                            }
                            next.push(state);
                        }
                    }
                    Statement::Return(expression, _) if phase == Phase::Program => {
                        for result in
                            self.eval(expression, state, Some(self.function_result), phase)?
                        {
                            let (state, value) = result.expression()?;
                            results.push(Outcome {
                                state,
                                value,
                                returned: true,
                            });
                        }
                    }
                    Statement::Expr(expression) if phase == Phase::Program => {
                        for result in self.eval(expression, state, None, phase)? {
                            if result.returned {
                                results.push(result);
                            } else {
                                if matches!(result.value, Value::Array(_)) {
                                    return Err("bind a byte array before using it".into());
                                }
                                next.push(result.state);
                            }
                        }
                    }
                    _ => return Err("unsupported statement in contract or proof expression".into()),
                }
            }
            if !self.checking_paths
                && next.is_empty()
                && (index + 1 < block.statements.len() || block.tail.is_some())
            {
                return Err("statement always returns before the end of its block".into());
            }
            active = next;
        }
        for state in active {
            if let Some(tail) = &block.tail {
                results.extend(self.eval(tail, state, expected, phase)?);
            } else {
                results.push(Outcome::value(state, Value::Unit));
            }
        }
        for result in &mut results {
            result.state.variables = initial_variables.clone();
        }
        Ok(results)
    }

    fn eval(
        &self,
        expression: &Expr,
        state: State,
        expected: Option<&Type>,
        phase: Phase,
    ) -> Check<Vec<Outcome>> {
        let remaining = self
            .remaining_evaluations
            .get()
            .checked_sub(1)
            .ok_or("source verification exceeded the bootstrap evaluation limit")?;
        self.remaining_evaluations.set(remaining);
        let results = match expression {
            Expr::Number(value) => {
                let default = if phase == Phase::Logic {
                    Type::Natural
                } else {
                    Type::UnsignedWord
                };
                let ty = expected
                    .filter(|ty| numeric_type(ty))
                    .unwrap_or(&default)
                    .clone();
                if numeric_limit(&ty).is_some_and(|max| *value as i128 > max) {
                    return Err(format!("literal {value} does not fit {ty:?}"));
                }
                let value = Value::Number(ty, Affine::constant(*value as i128));
                vec![Outcome::value(state, value)]
            }
            Expr::Bool(value) => vec![Outcome::value(
                state,
                Value::Bool(Condition::Constant(*value)),
            )],
            Expr::Name(name) => {
                let value = state
                    .variables
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown name {name}"))?;
                vec![Outcome::value(state, value)]
            }
            Expr::Array(elements) if phase == Phase::Program => {
                let mut partials = vec![(state, Vec::new())];
                for element in elements {
                    let mut next = Vec::new();
                    for (state, values) in partials {
                        for item in self.eval(element, state, Some(&Type::UInt8), phase)? {
                            let (state, value) = item.expression()?;
                            let mut values = values.clone();
                            values.push(value.number()?.1);
                            next.push((state, values));
                        }
                    }
                    partials = next;
                }
                partials
                    .into_iter()
                    .map(|(state, bytes)| Outcome::value(state, Value::Array(bytes)))
                    .collect()
            }
            Expr::Borrow(value) if phase == Phase::Program => {
                let mut results = Vec::new();
                if !matches!(value.as_ref(), Expr::Name(_)) {
                    return Err("borrow requires a local byte array name".into());
                }
                for result in self.eval(value, state, None, phase)? {
                    let (state, value) = result.expression()?;
                    let Value::Array(bytes) = value else {
                        return Err("borrow requires a byte array".into());
                    };
                    results.push(Outcome::value(state, Value::Slice(Sequence::Array(bytes))));
                }
                results
            }
            Expr::Length(value) => {
                let mut results = Vec::new();
                for result in self.eval(value, state, Some(&slice_type()), phase)? {
                    let (state, value) = result.expression()?;
                    results.push(Outcome::value(
                        state,
                        Value::Number(Type::UnsignedWord, value.slice()?.len()),
                    ));
                }
                results
            }
            Expr::Index(value, index) => {
                let Expr::Number(index) = index.as_ref() else {
                    return Err("bootstrap supports only literal byte indexes".into());
                };
                let mut results = Vec::new();
                for result in self.eval(value, state, Some(&slice_type()), phase)? {
                    let (state, value) = result.expression()?;
                    let sequence = value.slice()?;
                    self.require_read(&sequence)?;
                    let byte = self.index(&state, &sequence, *index)?;
                    results.push(Outcome::value(state, Value::Number(Type::UInt8, byte)));
                }
                results
            }
            Expr::Binary(op, lhs, rhs, ..) => self.binary(*op, lhs, rhs, state, expected, phase)?,
            Expr::Call {
                path,
                type_arguments,
                args,
                ..
            } if type_arguments.is_empty() => self.call(path, args, state, phase)?,
            Expr::If {
                condition,
                then_block,
                else_block,
            } => {
                let mut results = Vec::new();
                for test in self.eval(condition, state, Some(&Type::Bool), phase)? {
                    let (state, value) = test.expression()?;
                    let condition = value.condition()?;
                    if let Some(state) =
                        condition.branch(state.clone(), true, self.checking_paths)?
                    {
                        results.extend(self.block(then_block, state, expected, phase)?);
                    }
                    if let Some(state) = condition.branch(state, false, self.checking_paths)? {
                        if let Some(block) = else_block {
                            results.extend(self.block(block, state, expected, phase)?);
                        } else {
                            results.push(Outcome::value(state, Value::Unit));
                        }
                    }
                }
                results
            }
            Expr::Match { value, arms } if phase == Phase::Program => {
                let ((binder, success), error) = result_arms(arms)?;
                let mut results = Vec::new();
                for result in self.eval(value, state, Some(&self.spec.result_type()), phase)? {
                    let (state, value) = result.expression()?;
                    if !self.checking_paths || matches!(value, Value::Error) {
                        results.extend(self.block(error, state.clone(), expected, phase)?);
                    }
                    if !self.checking_paths || matches!(value, Value::Success(_)) {
                        let mut state = state;
                        let payload = match value {
                            Value::Success(payload) => payload,
                            _ => Affine::constant(0),
                        };
                        state.bind(binder, Value::Number(Type::UInt16, payload))?;
                        let mut outcomes = self.block(success, state, expected, phase)?;
                        for outcome in &mut outcomes {
                            outcome.state.variables.remove(binder);
                        }
                        results.extend(outcomes);
                    }
                }
                results
            }
            _ => return Err("unsupported expression in this bootstrap context".into()),
        };
        if matches!(expression, Expr::If { .. } | Expr::Match { .. })
            && results
                .iter()
                .any(|result| matches!(result.value, Value::Slice(_) | Value::Array(_)))
        {
            return Err("branch expressions cannot produce byte arrays or slices".into());
        }
        if let Some(expected) = expected {
            for result in &results {
                if !result.returned && result.value.ty(self.spec).as_ref() != Some(expected) {
                    return Err(format!(
                        "expected {expected:?}, got {:?}",
                        result.value.ty(self.spec)
                    ));
                }
            }
        } else if matches!(expression, Expr::If { .. } | Expr::Match { .. }) {
            let mut types = results
                .iter()
                .filter(|result| !result.returned)
                .map(|result| result.value.ty(self.spec));
            if let Some(first) = types.next()
                && types.any(|ty| ty != first)
            {
                return Err("branches produce different types".into());
            }
        }
        Ok(results)
    }

    fn index(&self, state: &State, sequence: &Sequence, index: u64) -> Check<Affine> {
        if self.checking_paths {
            let min = sequence.len().bounds(state)?.min;
            if index as i128 >= min {
                return Err(format!(
                    "cannot prove byte index {index} is in bounds (known minimum slice length is {min})"
                ));
            }
        }
        match sequence {
            Sequence::Input => Ok(Affine::variable(Symbol::Byte(index))),
            Sequence::Array(bytes) => Ok(usize::try_from(index)
                .ok()
                .and_then(|index| bytes.get(index))
                .cloned()
                .unwrap_or_else(|| Affine::constant(0))),
        }
    }

    fn binary(
        &self,
        op: Op,
        lhs: &Expr,
        rhs: &Expr,
        state: State,
        expected: Option<&Type>,
        phase: Phase,
    ) -> Check<Vec<Outcome>> {
        if matches!(op, Op::And | Op::Or) {
            let mut results = Vec::new();
            let evaluate_rhs = op == Op::And;
            for lhs in self.eval(lhs, state, Some(&Type::Bool), phase)? {
                let (state, value) = lhs.expression()?;
                let condition = value.condition()?;
                if let Some(state) =
                    condition.branch(state.clone(), !evaluate_rhs, self.checking_paths)?
                {
                    results.push(Outcome::value(
                        state,
                        Value::Bool(Condition::Constant(!evaluate_rhs)),
                    ));
                }
                if let Some(state) = condition.branch(state, evaluate_rhs, self.checking_paths)? {
                    for rhs in self.eval(rhs, state, Some(&Type::Bool), phase)? {
                        let (state, value) = rhs.expression()?;
                        results.push(Outcome::value(state, value));
                    }
                }
            }
            return Ok(results);
        }
        if matches!(op, Op::Divide | Op::Modulo) {
            return Err("division and modulo require a separate proof rule".into());
        }
        // Give a bare literal the type of its numeric peer.
        let swapped = matches!(lhs, Expr::Number(_)) && !matches!(rhs, Expr::Number(_));
        let (first, second) = if swapped { (rhs, lhs) } else { (lhs, rhs) };
        let mut results = Vec::new();
        let numeric_expected = expected.filter(|ty| numeric_type(ty));
        for first_result in self.eval(first, state, numeric_expected, phase)? {
            let (state, value) = first_result.expression()?;
            let (ty, first_value) = value.number()?;
            for second_result in self.eval(second, state, Some(&ty), phase)? {
                let (state, value) = second_result.expression()?;
                let second_value = value.number()?.1;
                let (left, right) = if swapped {
                    (second_value, first_value.clone())
                } else {
                    (first_value.clone(), second_value)
                };
                let value = match op {
                    Op::Add => self.number(&state, ty.clone(), left.add(right)?)?,
                    Op::Subtract => self.number(&state, ty.clone(), left.subtract(right)?)?,
                    Op::Multiply => self.number(&state, ty.clone(), left.multiply(right)?)?,
                    _ => Value::Bool(Condition::Compare(op, left.subtract(right)?)),
                };
                results.push(Outcome::value(state, value));
            }
        }
        Ok(results)
    }

    fn call(
        &self,
        path: &[String],
        args: &[Expr],
        state: State,
        phase: Phase,
    ) -> Check<Vec<Outcome>> {
        if let [name] = path
            && name == "Error"
            && phase == Phase::Program
        {
            if !matches!(args, [Expr::Name(tag)] if tag == self.spec.error_tag) {
                return Err(format!(
                    "Error requires the {} variant",
                    self.spec.error_tag
                ));
            }
            return Ok(vec![Outcome::value(state, Value::Error)]);
        }
        let [argument] = args else {
            return Err(format!("{} requires one argument", path.join(".")));
        };
        let mut results = Vec::new();
        match path {
            [name] if name == "Success" && phase == Phase::Program => {
                for result in self.eval(argument, state, Some(&Type::UInt16), phase)? {
                    let (state, value) = result.expression()?;
                    results.push(Outcome::value(state, Value::Success(value.number()?.1)));
                }
            }
            [name] if matches!(name.as_str(), "UInt8" | "UInt16" | "UnsignedWord") => {
                let target = match name.as_str() {
                    "UInt8" => Type::UInt8,
                    "UInt16" => Type::UInt16,
                    _ => Type::UnsignedWord,
                };
                let literal_type = matches!(argument, Expr::Number(_)).then_some(&target);
                for result in self.eval(argument, state, literal_type, phase)? {
                    let (state, value) = result.expression()?;
                    let (source, value) = value.number()?;
                    if phase == Phase::Program && numeric_limit(&source).is_none() {
                        return Err("machine conversion requires an unsigned integer".into());
                    }
                    let value = self.number(&state, target.clone(), value)?;
                    results.push(Outcome::value(state, value));
                }
            }
            [name] if name == "to_natural" && phase == Phase::Logic => {
                for result in self.eval(argument, state, None, phase)? {
                    let (state, value) = result.expression()?;
                    let (source, value) = value.number()?;
                    if numeric_limit(&source).is_none() {
                        return Err("to_natural requires a machine integer".into());
                    }
                    results.push(Outcome::value(state, Value::Number(Type::Natural, value)));
                }
            }
            [name] if phase == Phase::Program && self.helpers.contains_key(name.as_str()) => {
                let reads = self.helpers[name.as_str()];
                for result in self.eval(argument, state, Some(&slice_type()), phase)? {
                    let (state, value) = result.expression()?;
                    if reads {
                        self.require_read(&value.slice()?)?;
                    }
                    // Callees are checked for all inputs. No result property beyond Bool is assumed.
                    results.push(Outcome::value(state, Value::Bool(Condition::Unknown)));
                }
            }
            [alias, name]
                if phase == Phase::Program
                    && Some(alias.as_str()) == self.import
                    && name == "read" =>
            {
                for result in self.eval(argument, state, Some(&slice_type()), phase)? {
                    let (state, value) = result.expression()?;
                    let sequence = value.slice()?;
                    self.require_read(&sequence)?;
                    if !self.checking_paths {
                        results.push(Outcome::value(state, Value::Error));
                        continue;
                    }
                    let guard = self.spec.truncated(&sequence)?;
                    if let Some(state) = guard.branch(state.clone(), true, true)? {
                        results.push(Outcome::value(state, Value::Error));
                    }
                    if let Some(state) = guard.branch(state, false, true)? {
                        for (state, value) in self.contract_value(state, sequence)? {
                            results.push(Outcome::value(state, Value::Success(value)));
                        }
                    }
                }
            }
            _ => return Err(format!("unknown or unsupported call to {}", path.join("."))),
        }
        Ok(results)
    }

    fn contract_value(&self, state: State, sequence: Sequence) -> Check<Vec<(State, Affine)>> {
        // The postcondition has its own scope and gets only the slice parameter.
        let caller_variables = state.variables.clone();
        let mut contract_state = state;
        contract_state.variables.clear();
        contract_state.bind(self.spec.parameter, Value::Slice(sequence))?;
        let logic = Self {
            reads_input: true,
            ..*self
        };
        let mut results = Vec::new();
        for result in logic.eval(
            self.spec.success,
            contract_state,
            Some(&Type::Natural),
            Phase::Logic,
        )? {
            let (mut state, value) = result.expression()?;
            let value = value.number()?.1;
            logic.number(&state, Type::UInt16, value.clone())?;
            state.variables = caller_variables.clone();
            results.push((state, value));
        }
        Ok(results)
    }
}

fn valid_local_type(ty: &Type) -> bool {
    numeric_limit(ty).is_some()
        || matches!(ty, Type::Bool)
        || *ty == supported_result()
        || matches!(ty, Type::Array(element, length) if **element == Type::UInt8 && *length > 0)
}

fn check_body(context: &Context<'_>, function: &Function) -> Check<Vec<Outcome>> {
    if let Some(body) = &function.body {
        crate::proof_budget::source_block_depth(body)?;
    }
    let mut state = State::default();
    if let [parameter] = function.params.as_slice() {
        state.bind(&parameter.name, Value::Slice(Sequence::Input))?;
    }
    let body = function.body.as_ref().ok_or("expected a function body")?;
    let outcomes = context.block(body, state, Some(&function.result), Phase::Program)?;
    if outcomes.is_empty() {
        return Err("function verification did not reach a result".into());
    }
    for outcome in &outcomes {
        if outcome.value.ty(context.spec).as_ref() != Some(&function.result) {
            return Err(format!(
                "function must return {:?} on every path",
                function.result
            ));
        }
    }
    Ok(outcomes)
}

fn check_provider(spec: &Spec<'_>, implementation: &Implementation) -> Check<()> {
    let [function] = implementation.functions.as_slice() else {
        return Err("expected exactly one provider function".into());
    };
    if implementation.contract != spec.contract
        || function.name != "read"
        || function.result != spec.result_type()
        || !function.imports.is_empty()
        || function.ensures.is_some()
        || !function.effects.is_empty()
        || !matches!(function.params.as_slice(), [parameter] if parameter.ty == slice_type())
    {
        return Err("provider must implement the selected read contract signature".into());
    }
    let helpers = BTreeMap::new();
    let remaining_evaluations = Cell::new(MAX_EVALUATIONS);
    let mut context = Context {
        spec,
        helpers: &helpers,
        import: None,
        reads_input: true,
        checking_paths: false,
        function_result: &function.result,
        remaining_evaluations: &remaining_evaluations,
    };
    let postcondition_error = |error| format!("invalid contract postcondition: {error}");
    context
        .contract_value(State::default(), Sequence::Input)
        .map_err(postcondition_error)?;
    // The type pass examines both branches, including code no valid input can reach.
    check_body(&context, function)?;
    context.checking_paths = true;

    // Check that the declared contract itself gives a valid machine value on every success path.
    let guard = spec.truncated(&Sequence::Input)?;
    if let Some(state) = guard.branch(State::default(), false, true)? {
        context
            .contract_value(state, Sequence::Input)
            .map_err(postcondition_error)?;
    }
    for result in check_body(&context, function)? {
        match result.value {
            Value::Error => {
                if !guard.prove(&result.state, true)? {
                    return Err(
                        "provider returns Error outside the contract's truncated-header case"
                            .into(),
                    );
                }
            }
            Value::Success(actual) => {
                if !guard.prove(&result.state, false)? {
                    return Err("provider returns Success where the contract requires a truncated-header error".into());
                }
                for (state, expected) in context.contract_value(result.state, Sequence::Input)? {
                    let equal = Condition::Compare(Op::Equal, actual.clone().subtract(expected)?);
                    if !equal.prove(&state, true)? {
                        return Err(
                            "provider success value does not satisfy the contract's exact result"
                                .into(),
                        );
                    }
                }
            }
            _ => unreachable!("provider result was type checked"),
        }
    }
    Ok(())
}

fn check_clients(spec: &Spec<'_>, client: &[Function]) -> Check<()> {
    let mut helpers = BTreeMap::new();
    let mut has_main = false;
    for function in client {
        let is_main = function.name == "main";
        let expected_signature = if is_main {
            !has_main && function.params.is_empty() && function.result == Type::UInt8
        } else {
            !helpers.contains_key(function.name.as_str())
                && !matches!(
                    function.name.as_str(),
                    "read"
                        | "UInt8"
                        | "UInt16"
                        | "UnsignedWord"
                        | "Success"
                        | "Error"
                        | "to_natural"
                )
                && matches!(function.params.as_slice(), [parameter] if parameter.ty == slice_type())
                && function.result == Type::Bool
        };
        if !expected_signature
            || function.ensures.is_some()
            || !function.requires.is_empty()
            || function.terminates
        {
            return Err(format!(
                "unsupported client signature for {}",
                function.name
            ));
        }
        let import = match function.imports.as_slice() {
            [] => None,
            [(alias, contract)] if contract == spec.contract => Some(alias.as_str()),
            _ => return Err(format!("unsupported contract imports on {}", function.name)),
        };
        let reads_input = read_effect(function)?;
        let remaining_evaluations = Cell::new(MAX_EVALUATIONS);
        let mut context = Context {
            spec,
            helpers: &helpers,
            import,
            reads_input,
            checking_paths: false,
            function_result: &function.result,
            remaining_evaluations: &remaining_evaluations,
        };
        let label = |error| format!("{}: {error}", function.name);
        check_body(&context, function).map_err(label)?;
        context.checking_paths = true;
        check_body(&context, function).map_err(label)?;
        if is_main {
            has_main = true;
        } else {
            helpers.insert(function.name.as_str(), reads_input);
        }
    }
    if !has_main {
        return Err("expected a main() -> UInt8 entry point".into());
    }
    Ok(())
}

pub fn verify_clients(contract: &Contract, client: &[Function]) -> Check<()> {
    check_contract_depth(contract)?;
    let spec =
        Spec::extract(contract).map_err(|error| format!("contract {}: {error}", contract.name))?;
    check_clients(&spec, client)
}

/// Check a provider independently so ordinary clients can use its result with
/// executable guards, even outside the narrower legacy client proof grammar.
pub fn verify_provider(contract: &Contract, implementation: &Implementation) -> Check<()> {
    check_contract_depth(contract)?;
    let spec =
        Spec::extract(contract).map_err(|error| format!("contract {}: {error}", contract.name))?;
    check_provider(&spec, implementation)
        .map_err(|error| format!("implementation {}: {error}", implementation.name))
}

pub fn frame_threshold(contract: &Contract) -> Option<u64> {
    check_contract_depth(contract).ok()?;
    if contract.opaque_types.is_empty() {
        Spec::extract(contract).ok().map(|spec| spec.header_size)
    } else {
        None
    }
}

fn check_contract_depth(contract: &Contract) -> Check<()> {
    for function in &contract.functions {
        for requirement in &function.requires {
            crate::proof_budget::source_depth(requirement)?;
        }
        if let Some(guarantee) = &function.ensures {
            crate::proof_budget::source_depth(guarantee)?;
        }
    }
    Ok(())
}
