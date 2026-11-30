// Copyright Bret Taylor

//! Match the initializer and chunk processing branches of the approved provider.

use super::finish::{
    BYTE, CHAIN, INPUT, OUTPUT, arguments, array_borrow, branch, expression, guard, length,
    lowered_tail, pass, span, zero_array,
};
use super::{
    Binary, Checked, Element, Expr, ExprKind, Function, Program, Stmt, Ty, WIDE, WORD, binary,
    call_with_result, effect_signature, find, increment, literal, local_id, signature, slice,
};

const MODEL: &str = include_str!("../../../../verification/sha256-update.model");

struct Calls {
    store_count: usize,
    store_chain: usize,
    load_chain: usize,
    compress: usize,
    copy_pending: usize,
}

pub(super) fn verify(program: &Program, scope: usize) -> Checked<String> {
    let lookup = |name| find(program, scope, name);
    let (initialize_fn, initialize) = lookup("initialize")?;
    let (read_count, _) = lookup("read_count")?;
    let (update_fn, advance) = lookup("update_message")?;
    let (copy_pending, copy) = lookup("copy_pending")?;
    let (_, begin) = lookup("begin")?;
    let (_, update) = lookup("update")?;
    let (_, workspace_size) = lookup("workspace_size")?;
    let calls = Calls {
        store_count: lookup("store_count")?.0,
        store_chain: lookup("store_chain")?.0,
        load_chain: lookup("load_chain")?.0,
        compress: lookup("compress")?.0,
        copy_pending,
    };

    let extent =
        public_begin(begin, initialize_fn).ok_or("invalid SHA-256 public begin projection")?;
    if !effect_signature(workspace_size, &[], WIDE, &[], &[])
        || !workspace_size.proof.requires.is_empty()
        || !workspace_size.body.statements.is_empty()
        || workspace_size
            .body
            .tail
            .as_deref()
            .and_then(|tail| literal(tail, WIDE))
            != Some(extent)
    {
        return Err("invalid SHA-256 workspace size projection".into());
    }

    let (count_at, chain_at, zero_from, zero_to, words) =
        initializer(initialize, &calls).ok_or("invalid SHA-256 initialize projection")?;
    let (update_extent, maximum) = public_update(update, read_count, update_fn)
        .ok_or("invalid SHA-256 public update projection")?;
    let pending = pending_copy(copy).ok_or("invalid SHA-256 pending copy projection")?;
    let (modulo, block) = update_message(advance, &calls, pending, extent, chain_at)
        .ok_or("invalid SHA-256 update-message projection")?;
    let model = format!(
        "truss-sha256-update-v1\nbegin workspace={extent} count=0 chain={words}\ninitialize count={count_at} chain={chain_at} zero={zero_from}..{zero_to}\nupdate workspace={update_extent} maximum={maximum} skip-empty\ncopy base={pending} from=0\nadvance modulo={modulo} short=room copy-buffered update-count\nadvance fill=0..room workspace={pending}..{extent} cursor=room\nadvance block={block} copy-remainder chain={chain_at} update-count=0\n"
    );
    if model != MODEL {
        return Err(
            "SHA-256 typed stream update differs from the mechanized workspace transition".into(),
        );
    }
    Ok(model)
}

fn returns_true(function: &Function) -> bool {
    function.proof.requires.is_empty()
        && function
            .body
            .tail
            .as_deref()
            .and_then(|value| literal(value, Ty::Bool))
            == Some(1)
}

fn extent_guard(statement: &Stmt) -> Option<u64> {
    let (input, extent) = binary(guard(statement)?, Binary::NotEqual, Ty::Bool)?;
    if !length(input, 0, OUTPUT) {
        return None;
    }
    literal(extent, WIDE)
}

fn public_begin(function: &Function, initialize: usize) -> Option<u64> {
    if !effect_signature(function, &[OUTPUT], Ty::Bool, &[], &[0]) || !returns_true(function) {
        return None;
    }
    let [extent, apply] = function.body.statements.as_slice() else {
        return None;
    };
    let [workspace] = arguments(expression(apply)?, initialize)? else {
        return None;
    };
    if !pass(workspace, 0, OUTPUT) {
        return None;
    }
    extent_guard(extent)
}

fn initializer(function: &Function, calls: &Calls) -> Option<(u64, u64, u64, u64, String)> {
    if !signature(function, &[OUTPUT], Ty::Unit, &[], &[0]) || function.body.tail.is_some() {
        return None;
    }
    let [
        Stmt::Set(words, array),
        count,
        chain,
        Stmt::Set(cursor, from),
        Stmt::While {
            condition, body, ..
        },
    ] = function.body.statements.as_slice()
    else {
        return None;
    };
    let ExprKind::Array(entries) = &array.kind else {
        return None;
    };
    if array.ty != CHAIN || entries.len() != 8 {
        return None;
    }
    let words_wire = entries
        .iter()
        .map(|value| literal(value, WORD).map(|word| word.to_string()))
        .collect::<Option<Vec<_>>>()?
        .join(",");
    let [output, count_at, value] = arguments(expression(count)?, calls.store_count)? else {
        return None;
    };
    let [workspace, chain_at, initial] = arguments(expression(chain)?, calls.store_chain)? else {
        return None;
    };
    let (position, end) = binary(condition, Binary::Less, Ty::Bool)?;
    let [
        Stmt::Store {
            base,
            index,
            value: zero,
        },
        next,
    ] = body.statements.as_slice()
    else {
        return None;
    };
    increment(next, *cursor)?;
    if !pass(output, 0, OUTPUT)
        || !pass(workspace, 0, OUTPUT)
        || body.tail.is_some()
        || literal(value, WIDE) != Some(0)
        || !array_borrow(initial, *words, CHAIN, slice(false))
        || local_id(position, WIDE) != Some(*cursor)
        || local_id(base, OUTPUT) != Some(0)
        || local_id(index, WIDE) != Some(*cursor)
        || literal(zero, BYTE) != Some(0)
    {
        return None;
    }
    Some((
        literal(count_at, WIDE)?,
        literal(chain_at, WIDE)?,
        literal(from, WIDE)?,
        literal(end, WIDE)?,
        words_wire,
    ))
}

fn public_update(function: &Function, read_count: usize, update: usize) -> Option<(u64, u64)> {
    if !effect_signature(function, &[OUTPUT, INPUT], Ty::Bool, &[0, 1], &[0])
        || !returns_true(function)
    {
        return None;
    }
    let [extent, Stmt::Set(total, read), reject, apply] = function.body.statements.as_slice()
    else {
        return None;
    };
    let [workspace] = call_with_result(read, read_count, WIDE)? else {
        return None;
    };
    let (size, incoming) = binary(guard(reject)?, Binary::Or, Ty::Bool)?;
    let (count, limit) = binary(size, Binary::Greater, Ty::Bool)?;
    let (input_len, room) = binary(incoming, Binary::Greater, Ty::Bool)?;
    let (maximum, used) = binary(room, Binary::Subtract, WIDE)?;
    let (condition, yes, no) = branch(expression(apply)?, Ty::Unit)?;
    let (length_arg, zero) = binary(condition, Binary::NotEqual, Ty::Bool)?;
    let [output, input, current] = arguments(lowered_tail(yes)?, update)? else {
        return None;
    };
    if !array_borrow(workspace, 0, OUTPUT, INPUT)
        || !pass(output, 0, OUTPUT)
        || !pass(input, 1, INPUT)
        || local_id(count, WIDE) != Some(*total)
        || local_id(used, WIDE) != Some(*total)
        || local_id(current, WIDE) != Some(*total)
        || !length(input_len, 1, INPUT)
        || !length(length_arg, 1, INPUT)
        || literal(zero, WIDE) != Some(0)
        || no.is_some()
        || literal(limit, WIDE)? != literal(maximum, WIDE)?
    {
        return None;
    }
    Some((extent_guard(extent)?, literal(maximum, WIDE)?))
}

fn pending_copy(function: &Function) -> Option<u64> {
    if !signature(function, &[OUTPUT, WIDE, INPUT], Ty::Unit, &[2], &[0])
        || function.body.tail.is_some()
    {
        return None;
    }
    let [
        Stmt::Set(cursor, from),
        Stmt::While {
            condition, body, ..
        },
    ] = function.body.statements.as_slice()
    else {
        return None;
    };
    let (position, until) = binary(condition, Binary::Less, Ty::Bool)?;
    let [Stmt::Store { base, index, value }, next] = body.statements.as_slice() else {
        return None;
    };
    increment(next, *cursor)?;
    let (pending_and_at, current) = binary(index, Binary::Add, WIDE)?;
    let (pending, at) = binary(pending_and_at, Binary::Add, WIDE)?;
    let ExprKind::Index {
        base: input,
        index: source,
        ..
    } = &value.kind
    else {
        return None;
    };
    if !length(until, 2, INPUT)
        || local_id(position, WIDE) != Some(*cursor)
        || literal(from, WIDE) != Some(0)
        || local_id(base, OUTPUT) != Some(0)
        || local_id(current, WIDE) != Some(*cursor)
        || local_id(at, WIDE) != Some(1)
        || value.ty != BYTE
        || local_id(input, INPUT) != Some(2)
        || local_id(source, WIDE) != Some(*cursor)
        || body.tail.is_some()
    {
        return None;
    }
    literal(pending, WIDE)
}

fn store_count(expression: &Expr, calls: &Calls) -> Option<()> {
    let [workspace, zero, total] = arguments(expression, calls.store_count)? else {
        return None;
    };
    let (before, incoming) = binary(total, Binary::Add, WIDE)?;
    (pass(workspace, 0, OUTPUT)
        && literal(zero, WIDE) == Some(0)
        && local_id(before, WIDE) == Some(2)
        && length(incoming, 1, INPUT))
    .then_some(())
}

fn short_chunk(statement: &Stmt, calls: &Calls, buffered: usize, room: usize) -> Option<()> {
    let (condition, yes, no) = branch(expression(statement)?, Ty::Unit)?;
    let (incoming, available) = binary(condition, Binary::Less, Ty::Bool)?;
    let [copy, record, Stmt::Return(unit)] = yes.statements.as_slice() else {
        return None;
    };
    let [workspace, destination, input] = arguments(expression(copy)?, calls.copy_pending)? else {
        return None;
    };
    store_count(expression(record)?, calls)?;
    (no.is_none()
        && yes.tail.is_none()
        && matches!(unit.kind, ExprKind::Unit)
        && length(incoming, 1, INPUT)
        && local_id(available, WIDE) == Some(room)
        && pass(workspace, 0, OUTPUT)
        && local_id(destination, WIDE) == Some(buffered)
        && pass(input, 1, INPUT))
    .then_some(())
}

struct Update<'a> {
    calls: &'a Calls,
    buffered: usize,
    room: usize,
    chain: usize,
    cursor: usize,
}

impl Update<'_> {
    fn topped_off(&self, statement: &Stmt, pending: u64, extent: u64) -> Option<()> {
        let (condition, yes, no) = branch(expression(statement)?, Ty::Unit)?;
        let (buffered, zero) = binary(condition, Binary::NotEqual, Ty::Bool)?;
        let [copy, compress, Stmt::Set(cursor, room)] = yes.statements.as_slice() else {
            return None;
        };
        let [output, at, input] = arguments(expression(copy)?, self.calls.copy_pending)? else {
            return None;
        };
        let [chain, block] = arguments(expression(compress)?, self.calls.compress)? else {
            return None;
        };
        let (start, end) = span(input, 1, INPUT, INPUT)?;
        let (block_start, block_end) = span(block, 0, OUTPUT, INPUT)?;
        (no.is_none()
            && yes.tail.is_none()
            && literal(zero, WIDE) == Some(0)
            && local_id(buffered, WIDE) == Some(self.buffered)
            && *cursor == self.cursor
            && local_id(room, WIDE) == Some(self.room)
            && pass(output, 0, OUTPUT)
            && local_id(at, WIDE) == Some(self.buffered)
            && literal(start, WIDE) == Some(0)
            && local_id(end, WIDE) == Some(self.room)
            && array_borrow(chain, self.chain, CHAIN, slice(true))
            && literal(block_start, WIDE) == Some(pending)
            && literal(block_end, WIDE) == Some(extent))
        .then_some(())
    }

    fn block_loop(&self, statement: &Stmt) -> Option<u64> {
        let Stmt::While {
            condition, body, ..
        } = statement
        else {
            return None;
        };
        let (remaining, width) = binary(condition, Binary::GreaterEqual, Ty::Bool)?;
        let width = literal(width, WIDE)?;
        let (input, cursor) = binary(remaining, Binary::Subtract, WIDE)?;
        let [compress, Stmt::Set(next, advance)] = body.statements.as_slice() else {
            return None;
        };
        let [chain, bytes] = arguments(expression(compress)?, self.calls.compress)? else {
            return None;
        };
        let (start, end) = span(bytes, 1, INPUT, INPUT)?;
        let (end_from, extent) = binary(end, Binary::Add, WIDE)?;
        let (then, step) = binary(advance, Binary::Add, WIDE)?;
        if !length(input, 1, INPUT)
            || body.tail.is_some()
            || [cursor, start, end_from, then]
                .iter()
                .any(|value| local_id(value, WIDE) != Some(self.cursor))
            || *next != self.cursor
            || literal(extent, WIDE) != Some(width)
            || literal(step, WIDE) != Some(width)
            || !array_borrow(chain, self.chain, CHAIN, slice(true))
        {
            return None;
        }
        Some(width)
    }

    fn commit(&self, remainder: &Stmt, chain: &Stmt, chain_at: u64) -> Option<()> {
        let [workspace, at, input] = arguments(expression(remainder)?, self.calls.copy_pending)?
        else {
            return None;
        };
        let (from, until) = span(input, 1, INPUT, INPUT)?;
        let [output, offset, words] = arguments(expression(chain)?, self.calls.store_chain)? else {
            return None;
        };
        (pass(workspace, 0, OUTPUT)
            && literal(at, WIDE) == Some(0)
            && local_id(from, WIDE) == Some(self.cursor)
            && length(until, 1, INPUT)
            && pass(output, 0, OUTPUT)
            && literal(offset, WIDE) == Some(chain_at)
            && array_borrow(words, self.chain, CHAIN, slice(false)))
        .then_some(())
    }
}

fn update_message(
    function: &Function,
    calls: &Calls,
    pending: u64,
    extent: u64,
    chain_at: u64,
) -> Option<(u64, u64)> {
    if !signature(function, &[OUTPUT, INPUT, WIDE], Ty::Unit, &[0, 1], &[0]) {
        return None;
    }
    let [
        Stmt::Set(buffered, tail),
        Stmt::Set(room, free),
        short,
        Stmt::Set(chain, blank),
        load,
        Stmt::Set(cursor, zero),
        fill,
        loop_stmt,
        remainder,
        record_chain,
    ] = function.body.statements.as_slice()
    else {
        return None;
    };
    let (count, width) = binary(tail, Binary::Modulo, WIDE)?;
    let width = literal(width, WIDE)?;
    let (block, used) = binary(free, Binary::Subtract, WIDE)?;
    let [workspace, work] = arguments(expression(load)?, calls.load_chain)? else {
        return None;
    };
    if local_id(count, WIDE) != Some(2)
        || literal(block, WIDE) != Some(width)
        || local_id(used, WIDE) != Some(*buffered)
        || literal(zero, WIDE) != Some(0)
        || zero_array(blank, Element::Unsigned(32)) != Some(8)
        || !array_borrow(workspace, 0, OUTPUT, INPUT)
        || !array_borrow(work, *chain, CHAIN, slice(true))
    {
        return None;
    }
    short_chunk(short, calls, *buffered, *room)?;
    let state = Update {
        calls,
        buffered: *buffered,
        room: *room,
        chain: *chain,
        cursor: *cursor,
    };
    state.topped_off(fill, pending, extent)?;
    let block = state.block_loop(loop_stmt)?;
    state.commit(remainder, record_chain, chain_at)?;
    store_count(function.body.tail.as_deref()?, calls)?;
    Some((width, block))
}
