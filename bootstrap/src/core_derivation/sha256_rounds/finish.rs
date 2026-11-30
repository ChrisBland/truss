// Copyright Bret Taylor

//! Match the public SHA-256 finalization and all of its byte and word views.

use super::{
    Binary, Block, Checked, Element, Expr, ExprKind, Function, Program, Stmt, Ty, WIDE, WORD,
    binary, call, call_with_result, effect_signature, find, increment, indexed, literal, local_id,
    signature, slice,
};
use crate::core_derivation::byte_order;

pub(super) const BYTE: Ty = Ty::Unsigned(8);
pub(super) const INPUT: Ty = Ty::Slice {
    element: Element::Unsigned(8),
    mutable: false,
};
pub(super) const OUTPUT: Ty = Ty::Slice {
    element: Element::Unsigned(8),
    mutable: true,
};
pub(super) const CHAIN: Ty = Ty::Array {
    element: Element::Unsigned(32),
    len: 8,
};
const MODEL: &str = include_str!("../../../../verification/sha256-finish.model");

pub(super) fn verify(program: &Program, scope: usize, order: usize) -> Checked<String> {
    byte_order::approved_projection(program, order)?;
    let (read_big, _) = find(program, order, "read_big_64")?;
    let (write_big, _) = find(program, order, "write_big_64")?;
    let (write_word, _) = find(program, order, "write_big_32")?;

    let (load_word, _) = find(program, scope, "load_word")?;
    let (compress, _) = find(program, scope, "compress")?;
    let (read_count, reader) = find(program, scope, "read_count")?;
    let (store_count, writer) = find(program, scope, "store_count")?;
    let (store_word, word_writer) = find(program, scope, "store_word")?;
    let (load_chain, chain_reader) = find(program, scope, "load_chain")?;
    let (store_chain, chain_writer) = find(program, scope, "store_chain")?;
    let (finish_message, padding) = find(program, scope, "finish_message")?;
    let (_, finish) = find(program, scope, "finish")?;

    count_reader(reader, read_big).ok_or("invalid SHA-256 finish count read")?;
    let count_width =
        byte_writer(writer, write_big, WIDE).ok_or("invalid SHA-256 finish count store")?;
    let word_width =
        byte_writer(word_writer, write_word, WORD).ok_or("invalid SHA-256 finish word store")?;
    let (load_words, load_offset, load_stride) =
        load_chain_loop(chain_reader, load_word).ok_or("invalid SHA-256 finish chain load")?;
    let (store_words, store_stride) =
        store_chain_loop(chain_writer, store_word).ok_or("invalid SHA-256 finish chain store")?;
    let (workspace, digest, maximum) = public_finish(finish, read_count, finish_message)
        .ok_or("invalid SHA-256 public finish projection")?;
    let layout = private_finish(padding, store_count, load_chain, compress, store_chain)
        .ok_or("invalid SHA-256 finish padding projection")?;
    if word_width != 4
        || load_words != store_words
        || load_stride != store_stride
        || layout.trailer_width != count_width
    {
        return Err("SHA-256 finish has inconsistent word and trailer extents".into());
    }
    let model = format!(
        "truss-sha256-finish-v1\n\
         finish workspace={workspace} digest={digest} maximum={maximum}\n\
         count read=8 write={count_width} multiplier={}\n\
         chain words={load_words} load={load_offset} stride={load_stride} store={}\n\
         padding zero={} modulo={} copy={} marker={}\n\
         boundary short={} single={} double={}\n\
         compress first=0..{} second={}..boundary\n",
        layout.length_scale,
        layout.output_offset,
        layout.padding_size,
        layout.block_size,
        layout.pending_offset,
        layout.marker,
        layout.threshold,
        layout.end_single,
        layout.end_double,
        layout.first_end,
        layout.second_start,
    );
    if model != MODEL {
        let mismatch = model
            .lines()
            .zip(MODEL.lines())
            .find(|(actual, expected)| actual != expected);
        return Err(match mismatch {
            Some((actual, expected)) => format!(
                "SHA-256 typed finish differs from the mechanized padding and output: {actual} (expected {expected})"
            ),
            None => "SHA-256 typed finish differs from the mechanized padding and output".into(),
        });
    }
    Ok(model)
}

pub(super) fn length(expression: &Expr, slot: usize, ty: Ty) -> bool {
    expression.ty == WIDE
        && matches!(&expression.kind, ExprKind::Len(value) if local_id(value, ty) == Some(slot))
}

pub(super) fn expression(statement: &Stmt) -> Option<&Expr> {
    match statement {
        Stmt::Eval(expression) => Some(expression),
        _ => None,
    }
}

pub(super) fn pass(expression: &Expr, slot: usize, ty: Ty) -> bool {
    local_id(expression, ty) == Some(slot)
        || (expression.ty == ty
            && matches!(&expression.kind, ExprKind::Borrow(value) if local_id(value, ty) == Some(slot)))
}

pub(super) fn branch(expression: &Expr, ty: Ty) -> Option<(&Expr, &Block, Option<&Block>)> {
    let ExprKind::If {
        condition,
        then_body,
        else_body,
    } = &expression.kind
    else {
        return None;
    };
    (expression.ty == ty).then_some((condition, then_body, else_body.as_ref()))
}

pub(super) fn guard(statement: &Stmt) -> Option<&Expr> {
    let (condition, yes, no) = branch(expression(statement)?, Ty::Unit)?;
    let [Stmt::Return(result)] = yes.statements.as_slice() else {
        return None;
    };
    (no.is_none() && yes.tail.is_none() && literal(result, Ty::Bool) == Some(0))
        .then_some(condition)
}

pub(super) fn arguments(expression: &Expr, target: usize) -> Option<&[Expr]> {
    call_with_result(expression, target, Ty::Unit)
}

pub(super) fn span(expression: &Expr, slot: usize, array: Ty, view: Ty) -> Option<(&Expr, &Expr)> {
    let ExprKind::Subslice { base, start, end } = &expression.kind else {
        return None;
    };
    let ExprKind::Borrow(value) = &base.kind else {
        return None;
    };
    (expression.ty == view && base.ty == view && local_id(value, array) == Some(slot))
        .then_some((start, end))
}

pub(super) fn array_borrow(expression: &Expr, id: usize, array: Ty, view: Ty) -> bool {
    expression.ty == view
        && matches!(&expression.kind, ExprKind::Borrow(value) if local_id(value, array) == Some(id))
}

pub(super) fn zero_array(expression: &Expr, element: Element) -> Option<usize> {
    let Ty::Array {
        element: actual,
        len,
    } = expression.ty
    else {
        return None;
    };
    let ExprKind::RepeatArray(value) = &expression.kind else {
        return None;
    };
    (actual == element && literal(value, element.ty()) == Some(0)).then_some(len)
}

fn count_reader(function: &Function, target: usize) -> Option<()> {
    if !signature(function, &[INPUT], WIDE, &[0], &[]) || !function.body.statements.is_empty() {
        return None;
    }
    let [input] = call_with_result(function.body.tail.as_deref()?, target, WIDE)? else {
        return None;
    };
    pass(input, 0, INPUT).then_some(())
}

fn byte_writer(function: &Function, target: usize, value: Ty) -> Option<u64> {
    if !signature(function, &[OUTPUT, WIDE, value], Ty::Unit, &[], &[0])
        || !function.body.statements.is_empty()
    {
        return None;
    }
    let [output, word] = arguments(function.body.tail.as_deref()?, target)? else {
        return None;
    };
    let (start, end) = span(output, 0, OUTPUT, OUTPUT)?;
    let (offset, width) = binary(end, Binary::Add, WIDE)?;
    if local_id(start, WIDE) != Some(1)
        || local_id(offset, WIDE) != Some(1)
        || local_id(word, value) != Some(2)
    {
        return None;
    }
    literal(width, WIDE)
}

fn fixed_loop(function: &Function) -> Option<(usize, u64, &Block)> {
    let [
        Stmt::Set(cursor, zero),
        Stmt::While {
            condition, body, ..
        },
    ] = function.body.statements.as_slice()
    else {
        return None;
    };
    let (at, end) = binary(condition, Binary::Less, Ty::Bool)?;
    if function.body.tail.is_some()
        || body.tail.is_some()
        || literal(zero, WIDE) != Some(0)
        || local_id(at, WIDE) != Some(*cursor)
    {
        return None;
    }
    Some((*cursor, literal(end, WIDE)?, body))
}

fn stride(expression: &Expr, cursor: usize) -> Option<u64> {
    let (index, scale) = binary(expression, Binary::Multiply, WIDE)?;
    if local_id(index, WIDE) != Some(cursor) {
        return None;
    }
    literal(scale, WIDE)
}

fn load_chain_loop(function: &Function, load_word: usize) -> Option<(u64, u64, u64)> {
    if !signature(function, &[INPUT, slice(true)], Ty::Unit, &[0], &[1]) {
        return None;
    }
    let (cursor, bound, body) = fixed_loop(function)?;
    let [Stmt::Store { base, index, value }, next] = body.statements.as_slice() else {
        return None;
    };
    increment(next, cursor)?;
    let [input, offset] = call(value, load_word)? else {
        return None;
    };
    let (first, step) = binary(offset, Binary::Add, WIDE)?;
    if local_id(base, slice(true)) != Some(1)
        || local_id(index, WIDE) != Some(cursor)
        || !pass(input, 0, INPUT)
    {
        return None;
    }
    Some((bound, literal(first, WIDE)?, stride(step, cursor)?))
}

fn store_chain_loop(function: &Function, store_word: usize) -> Option<(u64, u64)> {
    if !signature(
        function,
        &[OUTPUT, WIDE, slice(false)],
        Ty::Unit,
        &[2],
        &[0],
    ) {
        return None;
    }
    let (cursor, bound, body) = fixed_loop(function)?;
    let [store, next] = body.statements.as_slice() else {
        return None;
    };
    increment(next, cursor)?;
    let [output, offset, word] = arguments(expression(store)?, store_word)? else {
        return None;
    };
    let (first, step) = binary(offset, Binary::Add, WIDE)?;
    if !pass(output, 0, OUTPUT)
        || local_id(first, WIDE) != Some(1)
        || local_id(indexed(word, 2, slice(false))?, WIDE) != Some(cursor)
    {
        return None;
    }
    Some((bound, stride(step, cursor)?))
}

fn public_finish(function: &Function, count: usize, finish: usize) -> Option<(u64, u64, u64)> {
    if !effect_signature(function, &[INPUT, OUTPUT], Ty::Bool, &[0], &[1])
        || !function.proof.requires.is_empty()
        || literal(function.body.tail.as_deref()?, Ty::Bool) != Some(1)
    {
        return None;
    }
    let [extent, Stmt::Set(total, read), limit, apply] = function.body.statements.as_slice() else {
        return None;
    };
    let (workspace, output) = binary(guard(extent)?, Binary::Or, Ty::Bool)?;
    let (workspace_len, expected) = binary(workspace, Binary::NotEqual, Ty::Bool)?;
    let (output_len, required) = binary(output, Binary::Less, Ty::Bool)?;
    let (value, maximum) = binary(guard(limit)?, Binary::Greater, Ty::Bool)?;
    let [source] = call_with_result(read, count, WIDE)? else {
        return None;
    };
    let [input, output, recorded] = arguments(expression(apply)?, finish)? else {
        return None;
    };
    if !length(workspace_len, 0, INPUT)
        || !length(output_len, 1, OUTPUT)
        || local_id(value, WIDE) != Some(*total)
        || !pass(source, 0, INPUT)
        || !pass(input, 0, INPUT)
        || !pass(output, 1, OUTPUT)
        || local_id(recorded, WIDE) != Some(*total)
    {
        return None;
    }
    Some((
        literal(expected, WIDE)?,
        literal(required, WIDE)?,
        literal(maximum, WIDE)?,
    ))
}

struct Layout {
    block_size: u64,
    padding_size: usize,
    pending_offset: u64,
    marker: u64,
    threshold: u64,
    end_single: u64,
    end_double: u64,
    trailer_width: u64,
    length_scale: u64,
    first_end: u64,
    second_start: u64,
    output_offset: u64,
}

fn copy_loop(
    condition: &Expr,
    body: &Block,
    cursor: usize,
    buffered: usize,
    padding: usize,
    ty: Ty,
) -> Option<u64> {
    let (offset, limit) = binary(condition, Binary::Less, Ty::Bool)?;
    let [Stmt::Store { base, index, value }, next] = body.statements.as_slice() else {
        return None;
    };
    increment(next, cursor)?;
    let ExprKind::Index {
        base: workspace,
        index: from,
        ..
    } = &value.kind
    else {
        return None;
    };
    let (pending, position) = binary(from, Binary::Add, WIDE)?;
    if body.tail.is_some()
        || local_id(offset, WIDE) != Some(cursor)
        || local_id(limit, WIDE) != Some(buffered)
        || local_id(base, ty) != Some(padding)
        || local_id(index, WIDE) != Some(cursor)
        || value.ty != BYTE
        || local_id(workspace, INPUT) != Some(0)
        || local_id(position, WIDE) != Some(cursor)
    {
        return None;
    }
    literal(pending, WIDE)
}

fn constant(expression: &Expr) -> Option<u64> {
    if let Some(value) = literal(expression, WIDE) {
        return Some(value);
    }
    let ExprKind::Binary {
        op, left, right, ..
    } = &expression.kind
    else {
        return None;
    };
    if expression.ty != WIDE {
        return None;
    }
    let left = constant(left)?;
    let right = constant(right)?;
    match op {
        Binary::Subtract => left.checked_sub(right),
        Binary::Multiply => left.checked_mul(right),
        _ => None,
    }
}

fn private_finish(
    function: &Function,
    store_count: usize,
    load_chain: usize,
    compress: usize,
    store_chain: usize,
) -> Option<Layout> {
    if !signature(function, &[INPUT, OUTPUT, WIDE], Ty::Unit, &[0], &[1]) {
        return None;
    }
    let [
        Stmt::Set(buffered, remainder),
        Stmt::Set(padding, blank),
        Stmt::Set(cursor, zero),
        Stmt::While {
            condition, body, ..
        },
        Stmt::Store { base, index, value },
        Stmt::Set(end, boundary),
        trailer,
        Stmt::Set(chain, initial),
        load,
        first,
        second,
    ] = function.body.statements.as_slice()
    else {
        return None;
    };
    let (total, block) = binary(remainder, Binary::Modulo, WIDE)?;
    let block_size = literal(block, WIDE)?;
    let padding_size = zero_array(blank, Element::Unsigned(8))?;
    if local_id(total, WIDE) != Some(2)
        || literal(zero, WIDE) != Some(0)
        || local_id(base, blank.ty) != Some(*padding)
        || local_id(index, WIDE) != Some(*buffered)
        || initial.ty != CHAIN
        || zero_array(initial, Element::Unsigned(32)) != Some(8)
    {
        return None;
    }

    let (choose, single, double) = branch(boundary, WIDE)?;
    let (tail, threshold) = binary(choose, Binary::Less, Ty::Bool)?;
    let double = double?;
    if local_id(tail, WIDE) != Some(*buffered)
        || !single.statements.is_empty()
        || !double.statements.is_empty()
    {
        return None;
    }

    let [pad, trailer_at, bits] = arguments(expression(trailer)?, store_count)? else {
        return None;
    };
    let (trailer_end, trailer_width) = binary(trailer_at, Binary::Subtract, WIDE)?;
    let (total, scale) = binary(bits, Binary::Multiply, WIDE)?;
    let [input, work] = arguments(expression(load)?, load_chain)? else {
        return None;
    };
    if !array_borrow(pad, *padding, blank.ty, OUTPUT)
        || local_id(trailer_end, WIDE) != Some(*end)
        || local_id(total, WIDE) != Some(2)
        || !pass(input, 0, INPUT)
        || !array_borrow(work, *chain, CHAIN, slice(true))
    {
        return None;
    }

    let [work, bytes] = arguments(expression(first)?, compress)? else {
        return None;
    };
    let (start, first_end) = span(bytes, *padding, blank.ty, INPUT)?;
    let first_end = literal(first_end, WIDE)?;
    let (second_condition, use_second, absent) = branch(expression(second)?, Ty::Unit)?;
    let (pad_end, block_end) = binary(second_condition, Binary::NotEqual, Ty::Bool)?;
    let [second_work, second_bytes] = arguments(lowered_tail(use_second)?, compress)? else {
        return None;
    };
    let (second_start, second_end) = span(second_bytes, *padding, blank.ty, INPUT)?;
    if !array_borrow(work, *chain, CHAIN, slice(true))
        || literal(start, WIDE) != Some(0)
        || absent.is_some()
        || local_id(pad_end, WIDE) != Some(*end)
        || literal(block_end, WIDE) != Some(first_end)
        || !array_borrow(second_work, *chain, CHAIN, slice(true))
        || local_id(second_end, WIDE) != Some(*end)
    {
        return None;
    }

    let [output, out_at, work] = arguments(function.body.tail.as_deref()?, store_chain)? else {
        return None;
    };
    if !pass(output, 1, OUTPUT) || !array_borrow(work, *chain, CHAIN, slice(false)) {
        return None;
    }
    Some(Layout {
        block_size,
        padding_size,
        pending_offset: copy_loop(condition, body, *cursor, *buffered, *padding, blank.ty)?,
        marker: literal(value, BYTE)?,
        threshold: constant(threshold)?,
        end_single: constant(single.tail.as_deref()?)?,
        end_double: constant(double.tail.as_deref()?)?,
        trailer_width: literal(trailer_width, WIDE)?,
        length_scale: literal(scale, WIDE)?,
        first_end,
        second_start: literal(second_start, WIDE)?,
        output_offset: literal(out_at, WIDE)?,
    })
}

pub(super) fn lowered_tail(block: &Block) -> Option<&Expr> {
    match (block.statements.as_slice(), block.tail.as_deref()) {
        ([], Some(tail)) | ([Stmt::Eval(tail)], None) => Some(tail),
        _ => None,
    }
}
