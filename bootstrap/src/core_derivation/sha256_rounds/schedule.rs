// Copyright Bret Taylor

//! Match the fixed-array schedule construction and its approved byte loader.

use super::{
    Binary, Block, Checked, Comparison, Element, Expr, ExprKind, Function, Predicate, Program,
    Stmt, Term, Ty, WIDE, WORD, WordInputs, WordProjection, binary, call, call_with_result, find,
    increment, literal, local_id, pair_of_requirements, signature, slice,
};

const BYTE: Ty = Ty::Unsigned(8);
const BYTES: Ty = Ty::Slice {
    element: Element::Unsigned(8),
    mutable: false,
};
const SCHEDULE: Ty = Ty::Array {
    element: Element::Unsigned(32),
    len: 64,
};
const MODEL: &str = include_str!("../../../../verification/sha256-schedule.model");

pub(super) fn verify(program: &Program, scope: usize, byte_order: usize) -> Checked<String> {
    let (read_id, read) = find(program, byte_order, "read_big_32")?;
    let (load_word_id, load_word) = find(program, scope, "load_word")?;
    let (load_id, load) = find(program, scope, "load_schedule")?;
    let (extend_id, extend) = find(program, scope, "extend_schedule")?;
    let (rotate_id, _) = find(program, scope, "rotate_right")?;
    let (rounds_id, _) = find(program, scope, "run_rounds")?;
    let (_, compress) = find(program, scope, "compress")?;

    let read = order_reader(read).ok_or("ByteOrder read_big_32 has a different checked summary")?;
    let width = loader(load_word, read_id).ok_or("SHA-256 load_word has a different byte view")?;
    let load =
        loading_loop(load, load_word_id).ok_or("invalid SHA-256 load_schedule projection")?;
    let extend =
        extension_loop(extend, rotate_id).ok_or("invalid SHA-256 extend_schedule projection")?;
    let zero_extent = composition(compress, load_id, extend_id, rounds_id)
        .ok_or("invalid SHA-256 compress composition")?;
    let model = format!(
        "truss-sha256-schedule-v1\nload width={width} weights={read}\n{load}\n{extend}\ncompress zero={zero_extent} load extend rounds\n",
    );
    if model != MODEL {
        return Err("SHA-256 typed message schedule differs from the mechanized expression".into());
    }
    Ok(model)
}

fn length_is(predicate: &Predicate, slot: usize, count: i128) -> bool {
    matches!(predicate, Predicate::Compare(Comparison::Equal, Term::Length(local), Term::Constant(extent))
        if *local == slot && *extent == count)
}

fn byte_weight(term: &Term, weights: &mut Vec<String>) -> Option<()> {
    if let Term::Add(left, right) = term {
        byte_weight(left, weights)?;
        return byte_weight(right, weights);
    }
    let (byte, weight) = match term {
        Term::Multiply(byte, weight) => {
            let Term::Constant(weight) = weight.as_ref() else {
                return None;
            };
            (byte.as_ref(), *weight)
        }
        byte => (byte, 1),
    };
    let Term::Index {
        local: 0,
        index,
        ty: BYTE,
    } = byte
    else {
        return None;
    };
    let Term::Constant(index) = index.as_ref() else {
        return None;
    };
    if *index != weights.len() as i128 || weights.len() == 4 {
        return None;
    }
    weights.push(weight.to_string());
    Some(())
}

fn order_reader(function: &Function) -> Option<String> {
    if function.parameters != 1
        || function.locals.first() != Some(&BYTES)
        || function.result != WORD
        || function.reads != [0]
        || !function.proof.writes.is_empty()
        || function.host_io
        || !function.has_proof
        || !function.proof.no_trap
        || !function.proof.terminates
        || function.borrowed_result.is_some()
        || !matches!(
            function.proof.requires.as_slice(),
            [Predicate::Compare(
                Comparison::GreaterEqual,
                Term::Length(0),
                Term::Constant(4)
            )]
        )
    {
        return None;
    }
    let (result, Predicate::Compare(Comparison::Equal, Term::Local(lhs), value)) =
        function.proof.ensures.as_ref()?
    else {
        return None;
    };
    if result != lhs {
        return None;
    }
    let mut weights = Vec::new();
    byte_weight(value, &mut weights)?;
    (weights.len() == 4).then(|| weights.join(","))
}

fn loader(function: &Function, read: usize) -> Option<u64> {
    if !signature(function, &[BYTES, WIDE], WORD, &[0], &[]) || !function.body.statements.is_empty()
    {
        return None;
    }
    let [Predicate::Compare(Comparison::LessEqual, Term::Add(start, width), Term::Length(0))] =
        function.proof.requires.as_slice()
    else {
        return None;
    };
    let Term::Constant(required) = width.as_ref() else {
        return None;
    };
    if !matches!(start.as_ref(), Term::Local(1)) {
        return None;
    }
    let [view] = call(function.body.tail.as_deref()?, read)? else {
        return None;
    };
    let ExprKind::Subslice { base, start, end } = &view.kind else {
        return None;
    };
    let ExprKind::Borrow(input) = &base.kind else {
        return None;
    };
    let (offset, width) = binary(end, Binary::Add, WIDE)?;
    let width = literal(width, WIDE)?;
    (view.ty == BYTES
        && base.ty == BYTES
        && local_id(input, BYTES) == Some(0)
        && local_id(start, WIDE) == Some(1)
        && local_id(offset, WIDE) == Some(1)
        && i128::from(width) == *required)
        .then_some(width)
}

struct Loop<'a> {
    cursor: usize,
    from: u64,
    until: u64,
    body: &'a Block,
}

fn loop_plan(function: &Function) -> Option<Loop<'_>> {
    let [
        Stmt::Set(cursor, from),
        Stmt::While {
            condition, body, ..
        },
    ] = function.body.statements.as_slice()
    else {
        return None;
    };
    let (counter, until) = binary(condition, Binary::Less, Ty::Bool)?;
    if function.body.tail.is_some()
        || body.tail.is_some()
        || local_id(counter, WIDE) != Some(*cursor)
    {
        return None;
    }
    Some(Loop {
        cursor: *cursor,
        from: literal(from, WIDE)?,
        until: literal(until, WIDE)?,
        body,
    })
}

fn schedule_store(statement: &Stmt, cursor: usize) -> Option<&Expr> {
    let Stmt::Store { base, index, value } = statement else {
        return None;
    };
    (local_id(base, slice(true)) == Some(0) && local_id(index, WIDE) == Some(cursor))
        .then_some(value)
}

fn loading_loop(function: &Function, load_word: usize) -> Option<String> {
    if !signature(function, &[slice(true), BYTES], Ty::Unit, &[1], &[0]) {
        return None;
    }
    let (schedule, block) = pair_of_requirements(&function.proof.requires)?;
    if !length_is(schedule, 0, 64) || !length_is(block, 1, 64) {
        return None;
    }
    let Loop {
        cursor,
        from,
        until,
        body,
    } = loop_plan(function)?;
    let [store, next] = body.statements.as_slice() else {
        return None;
    };
    increment(next, cursor)?;
    let [block, offset] = call(schedule_store(store, cursor)?, load_word)? else {
        return None;
    };
    let (position, stride) = binary(offset, Binary::Multiply, WIDE)?;
    if local_id(block, BYTES) != Some(1) || local_id(position, WIDE) != Some(cursor) {
        return None;
    }
    Some(format!(
        "load from={from} until={until} stride={}",
        literal(stride, WIDE)?
    ))
}

fn extension_loop(function: &Function, rotate: usize) -> Option<String> {
    if !signature(function, &[slice(true)], Ty::Unit, &[0], &[0]) {
        return None;
    }
    let [requirement] = function.proof.requires.as_slice() else {
        return None;
    };
    if !length_is(requirement, 0, 64) {
        return None;
    }
    let Loop {
        cursor,
        from,
        until,
        body,
    } = loop_plan(function)?;
    let [assignments @ .., store, next] = body.statements.as_slice() else {
        return None;
    };
    if assignments.len() != 5 {
        return None;
    }
    increment(next, cursor)?;
    let mut symbols = WordProjection {
        inputs: WordInputs::Schedule,
        cursor,
        rotate,
        local_words: Default::default(),
        local_sums: Default::default(),
    };
    symbols.assign(assignments)?;
    let word = symbols.word(schedule_store(store, cursor)?)?;
    Some(format!("extend from={from} until={until} {word}"))
}

fn array_borrow(expression: &Expr, slot: usize, mutable: bool) -> bool {
    expression.ty == slice(mutable)
        && matches!(&expression.kind, ExprKind::Borrow(value) if local_id(value, SCHEDULE) == Some(slot))
}

fn composition(function: &Function, load: usize, extend: usize, rounds: usize) -> Option<usize> {
    if !signature(function, &[slice(true), BYTES], Ty::Unit, &[0, 1], &[0]) {
        return None;
    }
    let (state, block) = pair_of_requirements(&function.proof.requires)?;
    if !length_is(state, 0, 8) || !length_is(block, 1, 64) {
        return None;
    }
    let [
        Stmt::Set(slot, array),
        Stmt::Eval(load_call),
        Stmt::Eval(extend_call),
    ] = function.body.statements.as_slice()
    else {
        return None;
    };
    let ExprKind::RepeatArray(value) = &array.kind else {
        return None;
    };
    if array.ty != SCHEDULE || literal(value, WORD) != Some(0) {
        return None;
    }
    let [load_schedule, block] = call_with_result(load_call, load, Ty::Unit)? else {
        return None;
    };
    let [extend_schedule] = call_with_result(extend_call, extend, Ty::Unit)? else {
        return None;
    };
    let [state, round_schedule] =
        call_with_result(function.body.tail.as_deref()?, rounds, Ty::Unit)?
    else {
        return None;
    };
    (array_borrow(load_schedule, *slot, true)
        && local_id(block, BYTES) == Some(1)
        && array_borrow(extend_schedule, *slot, true)
        && local_id(state, slice(true)) == Some(0)
        && array_borrow(round_schedule, *slot, false))
    .then_some(64)
}
