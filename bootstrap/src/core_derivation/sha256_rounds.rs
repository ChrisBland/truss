// Copyright Bret Taylor

//! Relate the published SHA-256 compression source to its Lean model.

mod finish;
mod schedule;
mod update;

use std::{collections::BTreeMap, fmt::Write as _, process::ExitCode};

use truss::digest::sha256;

use crate::{
    core_validate,
    ir::{Binary, Block, Callee, Element, Expr, ExprKind, Function, Program, Stmt, Ty},
    package::{Inputs, TARGET},
    proof::{self, Comparison, Predicate, Term},
    proof_cache::Cache,
};

const MODEL: &str = include_str!("../../../verification/sha256-rounds.model");
const WIDE: Ty = Ty::Unsigned(64);
const WORD: Ty = Ty::Unsigned(32);
const MODULUS: u64 = 1 << 32;
const CONSTANTS: Ty = Ty::Array {
    element: Element::Unsigned(32),
    len: 64,
};

type Checked<T> = Result<T, String>;

pub(super) fn execute(inputs: &Inputs) -> Checked<ExitCode> {
    verify(inputs, Coverage::Rounds)
}

pub(super) fn execute_block(inputs: &Inputs) -> Checked<ExitCode> {
    verify(inputs, Coverage::Block)
}

pub(super) fn execute_finish(inputs: &Inputs) -> Checked<ExitCode> {
    verify(inputs, Coverage::Finish)
}

pub(super) fn execute_stream(inputs: &Inputs) -> Checked<ExitCode> {
    verify(inputs, Coverage::Stream)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Coverage {
    Rounds,
    Block,
    Finish,
    Stream,
}

fn verify(inputs: &Inputs, coverage: Coverage) -> Checked<ExitCode> {
    let loaded = inputs.load_checked_lock()?;
    let scope = loaded
        .bindings
        .iter()
        .position(|binding| {
            binding.declaring.is_none()
                && binding.contract.name == "Sha256"
                && binding.contract_scope.0 == "truss/crypto/sha256"
                && binding.contract_scope.1 == "1.0.0"
                && binding.provider_scope.0 == "truss/crypto/sha256/inline"
                && binding.provider_scope.1 == "1.0.0"
        })
        .ok_or("expected the published Sha256 1.0.0 binding")?;
    let byte_order = if coverage != Coverage::Rounds {
        let provider = &loaded.bindings[scope].provider_scope;
        Some(
            loaded
                .bindings
                .iter()
                .position(|binding| {
                    binding.declaring.as_ref() == Some(provider)
                        && binding.contract.name == "ByteOrder"
                        && binding.contract_scope.0 == "truss/encoding/byte-order"
                        && binding.contract_scope.1 == "1.0.0"
                        && binding.provider_scope.0 == "truss/encoding/byte-order/inline"
                        && binding.provider_scope.1 == "1.0.0"
                })
                .ok_or("expected the published ByteOrder 1.0.0 binding of Sha256")?,
        )
    } else {
        None
    };
    let program = loaded.elaborate()?;
    core_validate::validate(&program).map_err(|error| format!("invalid typed core: {error}"))?;
    let model = project(&program, scope)?;
    if model != MODEL {
        return Err("SHA-256 typed round loop differs from the mechanized expression".into());
    }
    proof::verify_provider_functions(&program, &mut Cache::default(), |function| {
        function.representation_scope == Some(scope)
            || byte_order.is_some_and(|order| function.representation_scope == Some(order))
    })?;
    if let Some(order) = byte_order {
        let schedule = schedule::verify(&program, scope, order)?;
        if matches!(coverage, Coverage::Finish | Coverage::Stream) {
            let finish = finish::verify(&program, scope, order)?;
            if coverage == Coverage::Stream {
                let update = update::verify(&program, scope)?;
                println!(
                    "verified truss-sha256-stream-v1 for typed Sha256 1.0.0 initialization, update, and finalization\n\
                     target {TARGET}\n\
                     scope admitted chunk partitions, exact digest prefix, and failure frames\n\
                     source-sha256 {}\nlock-sha256 {}\nround-model-sha256 {}\nschedule-model-sha256 {}\nfinish-model-sha256 {}\nupdate-model-sha256 {}",
                    loaded.source_id,
                    loaded.lock_id,
                    sha256(model.as_bytes()),
                    sha256(schedule.as_bytes()),
                    sha256(finish.as_bytes()),
                    sha256(update.as_bytes()),
                );
                return Ok(ExitCode::SUCCESS);
            }
            println!(
                "verified truss-sha256-finish-v1 for typed Sha256 1.0.0 finalization\n\
                 target {TARGET}\n\
                 scope public rejection, exact padding and digest output, and unchanged output suffix\n\
                 source-sha256 {}\nlock-sha256 {}\nround-model-sha256 {}\nschedule-model-sha256 {}\nfinish-model-sha256 {}",
                loaded.source_id,
                loaded.lock_id,
                sha256(model.as_bytes()),
                sha256(schedule.as_bytes()),
                sha256(finish.as_bytes()),
            );
            return Ok(ExitCode::SUCCESS);
        }
        println!(
            "verified truss-sha256-block-v1 for typed Sha256 1.0.0 compression\n\
             target {TARGET}\n\
             scope the message schedule, 64 rounds, and feed-forward for any 64-byte block and initialized eight-word state\n\
             source-sha256 {}\nlock-sha256 {}\nround-model-sha256 {}\nschedule-model-sha256 {}",
            loaded.source_id,
            loaded.lock_id,
            sha256(model.as_bytes()),
            sha256(schedule.as_bytes()),
        );
        return Ok(ExitCode::SUCCESS);
    }
    println!(
        "verified truss-sha256-rounds-v1 for the typed Sha256 1.0.0 round loop\n\
         target {TARGET}\n\
         scope all 64 rounds and feed-forward for an initialized eight-word state and a 64-word schedule\n\
         source-sha256 {}\nlock-sha256 {}\ncore-model-sha256 {}",
        loaded.source_id,
        loaded.lock_id,
        sha256(model.as_bytes()),
    );
    Ok(ExitCode::SUCCESS)
}

fn project(program: &Program, scope: usize) -> Checked<String> {
    let (rotate_id, rotate) = find(program, scope, "rotate_right")?;
    let (add_id, add) = find(program, scope, "add_word")?;
    let (_, rounds) = find(program, scope, "run_rounds")?;
    let rotation = rotation_width(rotate).ok_or_else(|| unsupported(rotate))?;
    let modulus = addition_modulus(add).ok_or_else(|| unsupported(add))?;
    let plan = rounds_plan(rounds, rotate_id, add_id).ok_or_else(|| unsupported(rounds))?;
    let mut model = String::from("truss-sha256-rounds-v1\n");
    writeln!(model, "rotate {rotation}\nadd {modulus}\n{plan}").expect("writing into a String");
    Ok(model)
}

fn find<'a>(program: &'a Program, scope: usize, name: &str) -> Checked<(usize, &'a Function)> {
    program
        .functions
        .iter()
        .enumerate()
        .find(|(_, function)| function.representation_scope == Some(scope) && function.name == name)
        .ok_or_else(|| format!("missing approved SHA-256 dependency operation {name}"))
}

fn unsupported(function: &Function) -> String {
    format!(
        "{} is outside the SHA-256 round derivation fragment",
        function.name
    )
}

fn signature(
    function: &Function,
    parameters: &[Ty],
    result: Ty,
    reads: &[usize],
    writes: &[usize],
) -> bool {
    effect_signature(function, parameters, result, reads, writes)
        && function.proof.ensures.is_none()
}

fn effect_signature(
    function: &Function,
    parameters: &[Ty],
    result: Ty,
    reads: &[usize],
    writes: &[usize],
) -> bool {
    function.parameters == parameters.len()
        && function.locals.get(..function.parameters) == Some(parameters)
        && function.result == result
        && function.reads == reads
        && function.proof.writes == writes
        && !function.host_io
        && function.borrowed_result.is_none()
        && function.has_proof
        && function.proof.no_trap
        && function.proof.terminates
}

fn slice(mutable: bool) -> Ty {
    Ty::Slice {
        element: Element::Unsigned(32),
        mutable,
    }
}

fn local_id(expression: &Expr, ty: Ty) -> Option<usize> {
    match expression.kind {
        ExprKind::Local(id) if expression.ty == ty => Some(id),
        _ => None,
    }
}

fn literal(expression: &Expr, ty: Ty) -> Option<u64> {
    match expression.kind {
        ExprKind::Number(value) if expression.ty == ty => Some(value),
        _ => None,
    }
}

fn binary(expression: &Expr, op: Binary, ty: Ty) -> Option<(&Expr, &Expr)> {
    match &expression.kind {
        ExprKind::Binary {
            op: actual,
            left,
            right,
            ..
        } if *actual == op && expression.ty == ty => Some((left, right)),
        _ => None,
    }
}

fn cast(expression: &Expr, from: Ty, to: Ty) -> Option<&Expr> {
    match &expression.kind {
        ExprKind::Cast { value, .. } if expression.ty == to && value.ty == from => Some(value),
        _ => None,
    }
}

fn indexed(expression: &Expr, base_id: usize, base_ty: Ty) -> Option<&Expr> {
    match &expression.kind {
        ExprKind::Index { base, index, .. }
            if expression.ty == WORD && local_id(base, base_ty) == Some(base_id) =>
        {
            Some(index)
        }
        _ => None,
    }
}

fn call(expression: &Expr, id: usize) -> Option<&[Expr]> {
    call_with_result(expression, id, WORD)
}

fn call_with_result(expression: &Expr, id: usize, ty: Ty) -> Option<&[Expr]> {
    match &expression.kind {
        ExprKind::Call {
            callee: Callee::Function(target),
            args,
        } if id == *target && expression.ty == ty => Some(args),
        _ => None,
    }
}

fn pair_of_requirements(requirements: &[Predicate]) -> Option<(&Predicate, &Predicate)> {
    match requirements {
        [first, second] => Some((first, second)),
        [Predicate::And(first, second)] => Some((first, second)),
        _ => None,
    }
}

fn rotation_width(function: &Function) -> Option<u64> {
    if !signature(function, &[WORD, WIDE], WORD, &[], &[])
        || !function.calls.is_empty()
        || !function.body.statements.is_empty()
    {
        return None;
    }
    let (first, second) = pair_of_requirements(&function.proof.requires)?;
    if !matches!(
        first,
        Predicate::Compare(Comparison::Greater, Term::Local(1), Term::Constant(0))
    ) || !matches!(
        second,
        Predicate::Compare(Comparison::Less, Term::Local(1), Term::Constant(32))
    ) {
        return None;
    }
    let (right_shift, left_shift) = binary(function.body.tail.as_deref()?, Binary::BitOr, WORD)?;
    let (from_right, right_count) = binary(right_shift, Binary::ShiftRight, WORD)?;
    let (from_left, left_count) = binary(left_shift, Binary::ShiftLeft, WORD)?;
    let (width, complement) = binary(left_count, Binary::Subtract, WIDE)?;
    if local_id(from_right, WORD) != Some(0)
        || local_id(from_left, WORD) != Some(0)
        || local_id(right_count, WIDE) != Some(1)
        || local_id(complement, WIDE) != Some(1)
    {
        return None;
    }
    literal(width, WIDE)
}

fn reduced(expression: &Expr) -> Option<(&Expr, u64)> {
    let (sum, modulus) = binary(cast(expression, WIDE, WORD)?, Binary::Modulo, WIDE)?;
    Some((sum, literal(modulus, WIDE)?))
}

fn addition_modulus(function: &Function) -> Option<u64> {
    if !signature(function, &[WORD, WORD], WORD, &[], &[])
        || !function.calls.is_empty()
        || !function.proof.requires.is_empty()
        || !function.body.statements.is_empty()
    {
        return None;
    }
    let (sum, modulus) = reduced(function.body.tail.as_deref()?)?;
    let (left, right) = binary(sum, Binary::Add, WIDE)?;
    if local_id(cast(left, WORD, WIDE)?, WORD) != Some(0)
        || local_id(cast(right, WORD, WIDE)?, WORD) != Some(1)
    {
        return None;
    }
    Some(modulus)
}

enum WordInputs {
    Round { constants: usize },
    Schedule,
}

struct WordProjection {
    inputs: WordInputs,
    cursor: usize,
    rotate: usize,
    local_words: BTreeMap<usize, String>,
    local_sums: BTreeMap<usize, String>,
}

impl WordProjection {
    fn word(&self, expression: &Expr) -> Option<String> {
        if let Some(id) = local_id(expression, WORD) {
            return self.local_words.get(&id).cloned();
        }
        for (op, name) in [(Binary::BitAnd, "and"), (Binary::BitXor, "xor")] {
            if let Some((left, right)) = binary(expression, op, WORD) {
                if op == Binary::BitXor && literal(right, WORD) == Some(u64::from(u32::MAX)) {
                    return Some(format!("(not {})", self.word(left)?));
                }
                return Some(format!(
                    "({name} {} {})",
                    self.word(left)?,
                    self.word(right)?
                ));
            }
        }
        if let Some([word, count]) = call(expression, self.rotate) {
            let count = literal(count, WIDE)?;
            if (1..32).contains(&count) {
                return Some(format!("(ror {} {count})", self.word(word)?));
            }
            return None;
        }
        if let Some((word, count)) = binary(expression, Binary::ShiftRight, WORD) {
            let count = literal(count, WIDE)?;
            return (count < 32)
                .then(|| self.word(word).map(|word| format!("(shr {word} {count})")))?;
        }
        if let Some(input) = self.input_word(expression) {
            return Some(input);
        }
        let (sum, modulus) = reduced(expression)?;
        (modulus == MODULUS).then(|| self.sum(sum)).flatten()
    }

    fn input_word(&self, expression: &Expr) -> Option<String> {
        match self.inputs {
            WordInputs::Round { constants } => {
                for (slot, ty, name) in [
                    (constants, CONSTANTS, "constant"),
                    (1, slice(false), "scheduled"),
                ] {
                    if let Some(index) = indexed(expression, slot, ty)
                        && local_id(index, WIDE) == Some(self.cursor)
                    {
                        return Some(name.into());
                    }
                }
                None
            }
            WordInputs::Schedule => {
                let index = indexed(expression, 0, slice(true))?;
                let (cursor, offset) = binary(index, Binary::Subtract, WIDE)?;
                let offset = literal(offset, WIDE)?;
                (local_id(cursor, WIDE) == Some(self.cursor) && offset > 0)
                    .then(|| format!("previous{offset}"))
            }
        }
    }

    fn sum(&self, expression: &Expr) -> Option<String> {
        if let Some(id) = local_id(expression, WIDE) {
            return self.local_sums.get(&id).cloned();
        }
        if let Some(word) = cast(expression, WORD, WIDE) {
            return self.word(word);
        }
        let (left, right) = binary(expression, Binary::Add, WIDE)?;
        Some(format!("(+ {} {})", self.sum(left)?, self.sum(right)?))
    }

    fn assign(&mut self, statements: &[Stmt]) -> Option<()> {
        for statement in statements {
            let Stmt::Set(slot, value) = statement else {
                return None;
            };
            if value.ty == WORD {
                self.local_words.insert(*slot, self.word(value)?);
            } else if value.ty == WIDE && *slot != self.cursor {
                self.local_sums.insert(*slot, self.sum(value)?);
            } else {
                return None;
            }
        }
        Some(())
    }
}

fn increment(statement: &Stmt, cursor: usize) -> Option<()> {
    let Stmt::Set(slot, value) = statement else {
        return None;
    };
    let (old, one) = binary(value, Binary::Add, WIDE)?;
    (*slot == cursor && local_id(old, WIDE) == Some(cursor) && literal(one, WIDE) == Some(1))
        .then_some(())
}

fn rounds_plan(function: &Function, rotate: usize, add: usize) -> Option<String> {
    if !signature(
        function,
        &[slice(true), slice(false)],
        Ty::Unit,
        &[0, 1],
        &[0],
    ) || function.body.tail.is_some()
    {
        return None;
    }
    let (state, schedule) = pair_of_requirements(&function.proof.requires)?;
    if !matches!(
        state,
        Predicate::Compare(Comparison::Equal, Term::Length(0), Term::Constant(8))
    ) || !matches!(
        schedule,
        Predicate::Compare(Comparison::Equal, Term::Length(1), Term::Constant(64))
    ) {
        return None;
    }
    let [Stmt::Set(constants, table), statements @ ..] = function.body.statements.as_slice() else {
        return None;
    };
    let ExprKind::Array(entries) = &table.kind else {
        return None;
    };
    if table.ty != CONSTANTS || entries.len() != 64 {
        return None;
    }
    let constants_row = entries
        .iter()
        .map(|value| literal(value, WORD).map(|word| word.to_string()))
        .collect::<Option<Vec<_>>>()?
        .join(",");
    let (loads, rest) = statements.split_at_checked(8)?;
    let [
        Stmt::Set(cursor, zero),
        Stmt::While {
            condition, body, ..
        },
        stores @ ..,
    ] = rest
    else {
        return None;
    };
    if literal(zero, WIDE) != Some(0) || stores.len() != 8 {
        return None;
    }
    let (counter, bound) = binary(condition, Binary::Less, Ty::Bool)?;
    if local_id(counter, WIDE) != Some(*cursor) {
        return None;
    }
    let iterations = literal(bound, WIDE)?;
    let mut registers = WordProjection {
        inputs: WordInputs::Round {
            constants: *constants,
        },
        cursor: *cursor,
        rotate,
        local_words: BTreeMap::new(),
        local_sums: BTreeMap::new(),
    };
    let mut positions = Vec::new();
    let mut slots = Vec::new();
    for statement in loads {
        let Stmt::Set(slot, value) = statement else {
            return None;
        };
        let position = literal(indexed(value, 0, slice(true))?, WIDE)?;
        if position >= 8
            || registers
                .local_words
                .insert(*slot, format!("r{position}"))
                .is_some()
        {
            return None;
        }
        slots.push(*slot);
        positions.push(position.to_string());
    }

    if body.tail.is_some() || body.statements.len() != 15 {
        return None;
    }
    let (last, assignments) = body.statements.split_last()?;
    increment(last, *cursor)?;
    registers.assign(assignments)?;
    let assignments = slots
        .iter()
        .map(|slot| registers.local_words.get(slot).map(String::as_str))
        .collect::<Option<Vec<_>>>()?
        .join(" ");
    let mut feed = Vec::new();
    for statement in stores {
        let Stmt::Store { base, index, value } = statement else {
            return None;
        };
        let position = literal(index, WIDE)?;
        let [original, working] = call(value, add)? else {
            return None;
        };
        let slot = *slots.get(usize::try_from(position).ok()?)?;
        if local_id(base, slice(true)) != Some(0)
            || literal(indexed(original, 0, slice(true))?, WIDE)? != position
            || local_id(working, WORD) != Some(slot)
        {
            return None;
        }
        feed.push(position.to_string());
    }
    Some(format!(
        "constants {constants_row}\nload {}\niterations {iterations}\nassign {assignments}\nfeed {}",
        positions.join(","),
        feed.join(","),
    ))
}
