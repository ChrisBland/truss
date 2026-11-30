// Copyright Bret Taylor

//! Exact ARM64 lowering of the audited read-only byte fold.

use super::{Check, Linear, Relation, equal, implies, number, restrict};
use crate::{asm, core_derivation, ir::Program, linked::PureImage, verify_image::LinkedFunctions};

pub(crate) fn verify(
    image: &PureImage<'_>,
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
) -> Check<String> {
    let model = core_derivation::check_fingerprint_model(program, id)?;
    let range = linked
        .ranges
        .get(&id)
        .ok_or("missing linked byte fingerprint")?;
    if !linked.calls[&id].is_empty() {
        return Err("linked byte fingerprint must be a leaf".into());
    }
    let body = image
        .text
        .get(range.clone())
        .ok_or("invalid fingerprint range")?;
    let reference = asm::assemble(FOLD)?;
    if body != reference.text {
        let offset = body
            .iter()
            .zip(&reference.text)
            .position(|(actual, expected)| actual != expected)
            .unwrap_or(body.len().min(reference.text.len()));
        return Err(format!(
            "audited byte-fold instruction differs at native offset {:#x}",
            offset / 4 * 4
        ));
    }
    prove_index_bounds()?;
    Ok(format!(
        "scope selected linked read-only byte fingerprint\n\
         claim termination, one in-bounds byte read per element in order, wrapping 64-bit XOR-and-multiply fold, unchanged memory, no trap, and ABI restoration\n\
         premises valid AArch64 call with X0 as the live initialized readable slice base and X1 as its length, representable base + length, and ordinary uninterrupted execution; the loop uses no private stack bytes\n\
         core-model-sha256 {model}\n"
    ))
}

fn prove_index_bounds() -> Check<()> {
    let length = Linear::symbol(0);
    let index = Linear::symbol(1);
    let maximum = number(i128::from(u64::MAX));
    let next = index.clone().add(number(1))?;
    let entry = vec![length.clone(), maximum.clone().sub(length.clone())?];
    let first_remaining = length.clone().sub(number(1))?;
    for first in restrict(&entry, &length, Relation::Gt)? {
        if !implies(&first, &first_remaining)? {
            return Err("first fingerprint byte is not in bounds".into());
        }
    }
    let mut iteration = entry;
    let remaining = length.clone().sub(index.clone())?;
    iteration.extend([index, remaining.clone().sub(number(1))?]);
    let next_remaining = length.sub(next.clone())?;
    if !implies(&iteration, &maximum.sub(next)?)?
        || !implies(&iteration, &next_remaining)?
        || !implies(
            &iteration,
            &remaining.sub(next_remaining.clone())?.sub(number(1))?,
        )?
    {
        return Err("fingerprint iteration does not advance one in-bounds byte".into());
    }
    // B.LO takes another iteration only when the updated index is below the extent.
    for back_edge in restrict(&iteration, &next_remaining, Relation::Gt)? {
        if !implies(&back_edge, &next_remaining.clone().sub(number(1))?)? {
            return Err("fingerprint back edge does not preserve the byte bound".into());
        }
    }
    for exit in restrict(&iteration, &next_remaining, Relation::Le)? {
        if !equal(&exit, &next_remaining, &number(0))? {
            return Err("fingerprint exit does not reach the exact extent".into());
        }
    }
    Ok(())
}

// The entry skips the loop at length zero. At each iteration X13 is the
// prefix length and X12 the accumulator. LDRB zero-extends the selected byte
// into X1; EOR and MUL realize the bit-vector step in SequentialFingerprint.
const FOLD: &str = "
.text
.globl _main
_main:
    mov x8, x0
    mov x11, x1
    movz x16, #8997
    movk x16, #33826, lsl #16
    movk x16, #40164, lsl #32
    movk x16, #52210, lsl #48
    movz x17, #435
    movk x17, #256, lsl #32
    mov x12, x16
    movz x0, #0
    mov x13, x0
    cmp x13, x11
    b.hs done
byte:
    add x14, x13, #1
    ldrb w1, [x8, x13, lsl #0]
    eor x0, x12, x1
    mul x0, x0, x17
    mov x12, x0
    mov x13, x14
    cmp x13, x11
    b.lo byte
done:
    mov x0, x12
    ret
";
