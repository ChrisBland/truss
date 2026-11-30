// Copyright Bret Taylor

//! Check a whole symbolic-length cyclic probe against its linked ARM64 leaf.

use std::collections::BTreeMap;

use super::{Check, Linear, Path, Relation, constrain_width, implies, number, restrict};
use crate::{
    asm,
    ir::{Binary, Block, Element, Expr, ExprKind, Function, Stmt, Ty},
    linked::PureImage,
    verify_image::{self, BodyTarget, LinkedFunctions},
};

const WORD: Ty = Ty::Unsigned(64);

pub(crate) const INLINE_WORDS: usize = 23;
pub(crate) const INLINE_TARGET: usize = 16 * 4;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Inline {
    pub(crate) registers: [u8; 3],
    pub(crate) decisions: Option<[usize; 2]>,
}

pub(crate) fn inline_at(
    image: &PureImage<'_>,
    range: &std::ops::Range<usize>,
    at: usize,
) -> Check<Option<Inline>> {
    let word = |index: usize| {
        let start = at + 4 * index;
        if start >= range.end {
            return None;
        }
        image
            .text
            .get(start..start + 4)
            .map(|bytes| u32::from_le_bytes(bytes.try_into().unwrap()))
    };
    let Some(entry) = word(0) else {
        return Ok(None);
    };
    let Some(divide) = word(1) else {
        return Ok(None);
    };
    let prefix = entry & 0xffff_ffe0 == 0xb400_01c0
        && (19..=28).contains(&(entry & 31))
        && divide & 0xffe0_fc1f == 0x9ac0_0803
        && word(5) == Some(0xa940_1526); // LDP X6, X5, [X9].
    // Recognize a changed entry as an invalid inline bundle as well.
    let fused = word(15) == Some(0xd503_201f);
    let falls_through =
        |index| word(index) == Some(0xb400_001f + 32 * (INLINE_WORDS - index) as u32);
    let is_decision = |index| {
        falls_through(index) || word(index).is_some_and(|word| word & 0xfc00_0000 == 0x1400_0000)
    };
    let reference = (fused && is_decision(14) && is_decision(22)
        || word(14) == Some(0xd280_0000) && word(15) == Some(0xb400_011f))
        && word(16).is_some_and(|word| word & 0xfc00_0000 == 0x9400_0000);
    if !prefix && !reference {
        return Ok(None);
    }
    let address = word(4).ok_or("truncated inline cyclic record probe")?;
    let registers = [
        ((address >> 5) & 31) as u8,
        (entry & 31) as u8,
        ((divide >> 5) & 31) as u8,
    ];
    if registers.iter().any(|reg| !(19..=28).contains(reg)) {
        return Err("inline cyclic record probe requires saved arguments".into());
    }
    if at + INLINE_WORDS * 4 >= range.end {
        return Err("inline cyclic record probe has no continuation in its caller".into());
    }
    let continuation = at + INLINE_WORDS * 4;
    let decisions = if fused {
        let decide = |index: usize| {
            let position = at + 4 * index;
            if falls_through(index) {
                return Ok((continuation, true));
            }
            let target = verify_image::branch_target(image.text, position, 0x1400_0000)
                .ok_or("invalid inline cyclic record probe decision")?;
            if !range.contains(&target) || (at + 4..continuation).contains(&target) {
                return Err("inline cyclic record probe decision has an invalid target");
            }
            Ok((target, false))
        };
        let (absent, absent_continues) = decide(14)?;
        let (found, found_continues) = decide(22)?;
        if absent_continues == found_continues {
            return Err("inline cyclic record probe must select one continuation".into());
        }
        Some([(absent - range.start) / 4, (found - range.start) / 4])
    } else {
        None
    };
    let spec = INLINE_PROBE
        .replace("BASE", &format!("x{}", registers[0]))
        .replace("LENGTH", &format!("x{}", registers[1]))
        .replace("KEY", &format!("x{}", registers[2]));
    let (expected, labels) = asm::assemble_with_labels(&spec)?;
    let trap = image
        .text
        .len()
        .checked_sub(4)
        .ok_or("missing terminal trap")?;
    if image.text[trap..] != 0xd420_0000u32.to_le_bytes() {
        return Err("inline cyclic record probe lacks the terminal trap".into());
    }
    assert_eq!(expected.text.len(), (INLINE_WORDS + 1) * 4);
    assert_eq!(labels["binding"] as usize, INLINE_TARGET);
    for (index, expected) in expected.text[..INLINE_WORDS * 4]
        .as_chunks::<4>()
        .0
        .iter()
        .enumerate()
    {
        let offset = index * 4;
        let valid = if fused && matches!(index, 14 | 15 | 22) {
            // Both jumps and the exact skipped alignment word were decoded above.
            true
        } else if offset == INLINE_TARGET {
            word(index).is_some_and(|word| word & 0xfc00_0000 == 0x9400_0000)
        } else if offset == labels["overflow"] as usize {
            verify_image::branch_target(image.text, at + offset, 0x1400_0000) == Some(trap)
        } else {
            word(index) == Some(u32::from_le_bytes(*expected))
        };
        if !valid {
            return Err(format!(
                "inline cyclic record probe differs at native offset {offset:#x}"
            ));
        }
    }
    Ok(Some(Inline {
        registers,
        decisions,
    }))
}

pub(crate) fn admits(function: &Function) -> bool {
    let &[slice, WORD, ..] = function.locals.as_slice() else {
        return false;
    };
    let Ty::Slice {
        element: element @ Element::Record { words: 2, .. },
        mutable: true,
    } = slice
    else {
        return false;
    };
    if function.parameters != 2
        || function.result != Ty::Bool
        || function.host_io
        || function.reads != [0]
        || function.proof.writes != [0]
        || !function.calls.is_empty()
    {
        return false;
    }

    let [
        Stmt::Set(length, len),
        Stmt::Eval(empty),
        Stmt::Set(index, rem),
        Stmt::Set(remaining, initial),
        Stmt::While {
            condition, body, ..
        },
    ] = function.body.statements.as_slice()
    else {
        return false;
    };
    let make_local = |ty, slot| {
        move |value: &Expr| {
            value.ty == ty && matches!(value.kind, ExprKind::Local(id) if id == slot)
        }
    };
    let table = make_local(slice, 0);
    let key = make_local(WORD, 1);
    let length_value = make_local(WORD, *length);
    let index_value = make_local(WORD, *index);
    let remaining_value = make_local(WORD, *remaining);
    if !distinct_locals(&[0, 1, *length, *index, *remaining])
        || len.ty != WORD
        || !matches!(&len.kind, ExprKind::Len(base) if table(base))
        || !test(
            empty,
            |test| binary(test, Binary::Equal, Ty::Bool, false, length_value, word(0)),
            |body| returns(body, false),
        )
        || !binary(rem, Binary::Modulo, WORD, true, key, length_value)
        || !length_value(initial)
        || !binary(
            condition,
            Binary::Greater,
            Ty::Bool,
            false,
            remaining_value,
            word(0),
        )
        || !function.body.tail.as_deref().is_some_and(boolean(false))
        || body.tail.is_some()
    {
        return false;
    }

    let [
        Stmt::Set(row, load),
        Stmt::Eval(found),
        Stmt::Set(next, increment),
        Stmt::Set(index_update, advance),
        Stmt::Set(remaining_update, decrement),
    ] = body.statements.as_slice()
    else {
        return false;
    };
    let row_value = make_local(element.ty(), *row);
    let next_value = make_local(WORD, *next);
    let field = |slot| {
        move |value: &Expr| {
            value.ty == WORD
                && matches!(&value.kind, ExprKind::Project { base, offset } if row_value(base) && *offset == slot)
        }
    };
    let [row_key, row_count] = [field(0), field(1)];
    distinct_locals(&[0, 1, *length, *index, *remaining, *row, *next])
        && load.ty == element.ty()
        && matches!(&load.kind, ExprKind::Index { base, index, .. } if table(base) && index_value(index))
        && test(
            found,
            |condition| {
                binary(
                    condition,
                    Binary::Or,
                    Ty::Bool,
                    false,
                    |value| binary(value, Binary::Equal, Ty::Bool, false, row_count, word(0)),
                    |value| binary(value, Binary::Equal, Ty::Bool, false, row_key, key),
                )
            },
            |body| {
                let [Stmt::Store { base, index, value }, Stmt::Return(result)] =
                    body.statements.as_slice()
                else {
                    return false;
                };
                let ExprKind::Pack { tag: None, fields } = &value.kind else {
                    return false;
                };
                let [(0, new_key), (1, new_count)] = fields.as_slice() else {
                    return false;
                };
                body.tail.is_none()
                    && table(base)
                    && index_value(index)
                    && value.ty == element.ty()
                    && key(new_key)
                    && binary(new_count, Binary::Add, WORD, true, row_count, word(1))
                    && boolean(true)(result)
            },
        )
        && binary(increment, Binary::Add, WORD, true, index_value, word(1))
        && *index_update == *index
        && advance.ty == WORD
        && matches!(&advance.kind, ExprKind::If { condition, then_body, else_body: Some(other) }
            if binary(condition, Binary::Equal, Ty::Bool, false, next_value, length_value)
                && then_body.statements.is_empty() && then_body.tail.as_deref().is_some_and(word(0))
                && other.statements.is_empty() && other.tail.as_deref().is_some_and(next_value))
        && *remaining_update == *remaining
        && binary(
            decrement,
            Binary::Subtract,
            WORD,
            true,
            remaining_value,
            word(1),
        )
}

fn distinct_locals(locals: &[usize]) -> bool {
    locals
        .iter()
        .enumerate()
        .all(|(position, slot)| !locals[..position].contains(slot))
}

fn binary(
    expr: &Expr,
    operation: Binary,
    ty: Ty,
    checked: bool,
    first: impl FnOnce(&Expr) -> bool,
    second: impl FnOnce(&Expr) -> bool,
) -> bool {
    expr.ty == ty
        && matches!(&expr.kind, ExprKind::Binary { op, left, right, checked: guard }
            if *op == operation && *guard == checked && first(left) && second(right))
}

fn test(
    expr: &Expr,
    condition: impl FnOnce(&Expr) -> bool,
    body: impl FnOnce(&Block) -> bool,
) -> bool {
    expr.ty == Ty::Unit
        && matches!(&expr.kind, ExprKind::If { condition: test, then_body, else_body: None }
            if condition(test) && body(then_body))
}

fn returns(body: &Block, result: bool) -> bool {
    body.tail.is_none()
        && matches!(body.statements.as_slice(), [Stmt::Return(value)] if boolean(result)(value))
}

fn word(expected: u64) -> impl Fn(&Expr) -> bool {
    move |expr| expr.ty == WORD && matches!(expr.kind, ExprKind::Number(value) if value == expected)
}

fn boolean(expected: bool) -> impl Fn(&Expr) -> bool {
    move |expr| {
        expr.ty == Ty::Bool
            && matches!(expr.kind, ExprKind::Number(value) if value == u64::from(expected))
    }
}

pub(crate) fn verify(image: &PureImage<'_>, id: usize, linked: &LinkedFunctions) -> Check<String> {
    let range = linked.ranges[&id].clone();
    let calls = &linked.calls[&id];
    if !calls.is_empty() {
        return Err("cyclic record probe must be a leaf".into());
    }
    verify_leaf(image, range)?;
    Ok("scope symbolic-length cyclic probe over two-UInt64 records\n\
        claim loop entry, back edge, and exit establish termination and preserve the return value, count-overflow trap before any write, exact key/count reads and ordered count/key writes, and unchanged storage outside the selected row\n\
        premises valid AArch64 call with X0 as aligned slice base, X1 as length, and X2 as key, exclusive live initialized readable and writable rows, representable 16 * length and base + 16 * length, and ordinary uninterrupted execution\n"
        .into())
}

pub(crate) fn verify_leaf(image: &PureImage<'_>, range: std::ops::Range<usize>) -> Check<()> {
    let (bytes, relocations) =
        verify_image::normalize_body(image.text, range, &[], &BTreeMap::new())?;
    // Assemble an independent instruction specification. The single external
    // branch must reach the image's validated terminal BRK.
    let (paired, labels) = asm::assemble_with_labels(PROBE)?;
    let scalar_loads;
    let (expected, labels) = if bytes.len() == paired.text.len() {
        (paired, labels)
    } else {
        scalar_loads = PROBE.replace("ldp x6, x5, [x9]", "ldr x6, [x9]\n    ldr x5, [x9, #8]");
        asm::assemble_with_labels(&scalar_loads)?
    };
    if relocations != [(labels["overflow"] as usize, BodyTarget::Trap)] {
        return Err("record count overflow must reach the shared terminal trap".into());
    }
    if bytes != expected.text {
        let at = bytes
            .iter()
            .zip(&expected.text)
            .position(|(actual, expected)| actual != expected)
            .unwrap_or(bytes.len().min(expected.text.len()));
        return Err(format!(
            "cyclic record probe differs at native offset {:#x}",
            at / 4 * 4
        ));
    }
    prove_ranges()
}

// UDIV at a nonzero length followed by MSUB gives the unsigned residue:
// floor(key / length) * length <= key, with a difference less than length.
// No 64-bit wrap is possible in that product/subtraction.
fn prove_ranges() -> Check<()> {
    let length = Linear::symbol(0);
    let index = Linear::symbol(1);
    let remaining = Linear::symbol(2);
    let count = Linear::symbol(3);
    let next = index.clone().add(number(1))?;
    let step = remaining.clone().sub(number(1))?;
    let extent = length.clone().scale(16)?;
    let mut entry = vec![
        length.clone().sub(number(1))?,
        number(i128::from(u64::MAX)).sub(extent.clone())?,
        index.clone(),
        length.clone().sub(next.clone())?,
    ];
    // Reuse the source residue at entry with remaining = length.
    let loop_facts = |position: &Linear, left: &Linear| -> Check<Path> {
        Ok(vec![
            position.clone(),
            length.clone().sub(position.clone().add(number(1))?)?,
            left.clone().sub(number(1))?,
            length.clone().sub(left.clone())?,
        ])
    };
    require(&entry, loop_facts(&index, &length)?)?;
    entry.extend(loop_facts(&index, &remaining)?);
    // Each record access stays inside the caller's nonwrapping extent.
    require(
        &entry,
        [
            index.clone().scale(16)?,
            extent.sub(next.clone().scale(16)?)?,
            number(i128::from(u64::MAX)).sub(next.clone())?,
            step.clone(),
            remaining.sub(step.clone())?.sub(number(1))?,
        ],
    )?;
    let distance = next.clone().sub(length.clone())?;
    for (relation, position) in [(Relation::Eq, number(0)), (Relation::Lt, next)] {
        for wrap in restrict(&entry, &distance, relation)? {
            for back_edge in restrict(&wrap, &step, Relation::Gt)? {
                require(&back_edge, loop_facts(&position, &step)?)?;
            }
        }
    }

    // ADDS/B.LO accepts exactly a count whose increment fits in an unsigned
    // word. The other destination is BRK, reached before either store.
    constrain_width(&mut entry, &count, 64)?;
    let increment = count.add(number(1))?;
    let room = number(i128::from(u64::MAX)).sub(increment.clone())?;
    for success in restrict(&entry, &room, Relation::Ge)? {
        require(&success, [increment.clone(), room.clone()])?;
    }
    Ok(())
}

fn require(path: &Path, facts: impl IntoIterator<Item = Linear>) -> Check<()> {
    for fact in facts {
        if !implies(path, &fact)? {
            return Err("cyclic record probe range invariant is unestablished".into());
        }
    }
    Ok(())
}

const PROBE: &str = "
.text
.globl _main
_main:
    cbz x1, absent
    udiv x3, x2, x1
    msub x3, x3, x1, x2
    mov x4, x1
probe:
    add x9, x0, x3, lsl #4
    ldp x6, x5, [x9]
    cbz x5, found
    cmp x6, x2
    b.eq found
    add x3, x3, #1
    cmp x3, x1
    csel x3, xzr, x3, eq
    subs x4, x4, #1
    b.ne probe
absent:
    movz x0, #0
    ret
found:
    adds x5, x5, #1
    b.lo replace
overflow:
    b overflow
replace:
    str x5, [x9, #8]
    str x2, [x9]
    movz x0, #1
    ret
";

// Both paths bypass the linked reference. Apart from the register
// substitution and local continuation, this is the checked leaf profile.
// The final RET gives the assembler a concrete continuation label and is not
// part of the compared bundle.
const INLINE_PROBE: &str = "
.text
.globl _main
_main:
    cbz LENGTH, absent
    udiv x3, KEY, LENGTH
    msub x3, x3, LENGTH, KEY
    mov x4, LENGTH
probe:
    add x9, BASE, x3, lsl #4
    ldp x6, x5, [x9]
    cbz x5, found
    cmp x6, KEY
    b.eq found
    add x3, x3, #1
    cmp x3, LENGTH
    csel x3, xzr, x3, eq
    subs x4, x4, #1
    b.ne probe
absent:
    movz x0, #0
    cbz xzr, done
binding:
    bl binding
found:
    adds x5, x5, #1
    b.lo replace
overflow:
    b overflow
replace:
    str x5, [x9, #8]
    str KEY, [x9]
    movz x0, #1
done:
    ret
";
