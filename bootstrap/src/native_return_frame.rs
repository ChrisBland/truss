// Copyright Bret Taylor

//! A narrow, independent frame analysis for native stdout scopes.
//!
//! A checked local body restores incoming X29, X30 and SP on every returning
//! path and writes only below its entry SP. Direct callees must likewise
//! preserve that boundary and their caller's X29 and SP. The analysis assumes
//! sufficient aligned, nonwrapping writable stack and terminating traps.

use super::{BranchMode, BranchTest, Check, Instruction, Operand, decode_linked_branching};
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frame {
    sp: i64,
    saved: Option<i64>,
    frame_pointer: Option<i64>,
    incoming_link: bool,
    aliases: [Option<i64>; 29],
}

impl Frame {
    const ENTRY: Self = Self {
        sp: 0,
        saved: None,
        frame_pointer: None,
        incoming_link: true,
        aliases: [None; 29],
    };

    fn restored(&self) -> bool {
        self.sp == 0 && self.saved.is_none() && self.frame_pointer.is_none() && self.incoming_link
    }

    fn address(&self, register: u8) -> Option<i64> {
        match register {
            31 => Some(self.sp),
            29 => self.frame_pointer,
            _ => self.aliases.get(usize::from(register)).copied().flatten(),
        }
    }

    fn set_register(&mut self, register: u8, alias: Option<i64>) -> Check<()> {
        if matches!(register, 29 | 30) {
            return Err("unrecognized write to frame pointer or return register".into());
        }
        if let Some(place) = self.aliases.get_mut(usize::from(register)) {
            *place = alias;
        }
        Ok(())
    }

    fn set_sp(&mut self, sp: i64) -> Check<()> {
        if sp > self.saved.unwrap_or(0) || sp % 16 != 0 {
            return Err("stack adjustment crosses the local frame or breaks alignment".into());
        }
        self.sp = sp;
        Ok(())
    }

    fn save(&mut self, size: i64) -> Check<()> {
        if !self.restored() {
            return Err("canonical save is not at the incoming frame state".into());
        }
        self.sp = -size;
        self.saved = Some(self.sp);
        Ok(())
    }

    fn restore(&mut self, size: i64) -> Check<()> {
        if self.saved != Some(self.sp) || self.sp != -size {
            return Err("canonical restore does not use the incoming saved pair".into());
        }
        *self = Self::ENTRY;
        Ok(())
    }

    fn access(&mut self, register: u8, base: u8, offset: i64, size: i64, load: bool) -> Check<()> {
        let address = self.address(base);
        if load {
            self.set_register(register, None)?;
        }
        let address = match address {
            Some(address) => address,
            None if load && base != 29 => return Ok(()),
            None => {
                return Err("store or frame-pointer base is outside the local stack model".into());
            }
        };
        let first = address
            .checked_add(offset)
            .ok_or("stack address overflows")?;
        let last = first.checked_add(size).ok_or("stack access overflows")?;
        if first < self.sp || last > 0 || first % size != 0 {
            return Err("stack access crosses the current local frame".into());
        }
        if !load
            && self
                .saved
                .is_some_and(|pair| first < pair + 16 && pair < last)
        {
            return Err("store overlaps the saved return pair".into());
        }
        Ok(())
    }

    fn join(&mut self, other: Self) -> Check<bool> {
        if self.sp != other.sp
            || self.saved != other.saved
            || self.frame_pointer != other.frame_pointer
        {
            return Err("incompatible stack shapes at a native branch join".into());
        }
        let mut changed = self.incoming_link && !other.incoming_link;
        self.incoming_link &= other.incoming_link;
        for (known, incoming) in self.aliases.iter_mut().zip(other.aliases) {
            if known.is_some() && *known != incoming {
                *known = None;
                changed = true;
            }
        }
        Ok(changed)
    }
}

fn arithmetic(
    frame: &mut Frame,
    dst: u8,
    left: u8,
    right: Operand,
    width: u8,
    sub: bool,
    flags: bool,
) -> Check<()> {
    if dst == 29 {
        if let (31, Operand::Immediate(0), 64, false, false) = (left, right, width, sub, flags)
            && frame.saved == Some(frame.sp)
        {
            frame.frame_pointer = Some(frame.sp);
            return Ok(());
        }
        return Err("unrecognized frame-pointer assignment".into());
    }
    if dst == 31
        && !flags
        && let Operand::Immediate(amount) = right
    {
        if width != 64 {
            return Err("stack pointer assigned at unsupported width".into());
        }
        let base = match left {
            31 => frame.sp,
            29 => frame
                .frame_pointer
                .ok_or("stack pointer uses an unknown frame pointer")?,
            _ => return Err("stack pointer assigned from an unknown register".into()),
        };
        let amount = i64::try_from(amount).map_err(|_| "stack adjustment is out of range")?;
        let target = base
            .checked_add(if sub { -amount } else { amount })
            .ok_or("stack pointer overflows")?;
        return frame.set_sp(target);
    }
    let alias = if width == 64
        && !flags
        && let Operand::Immediate(amount) = right
    {
        let amount = i64::try_from(amount).map_err(|_| "stack alias offset is out of range")?;
        frame
            .address(left)
            .and_then(|base| base.checked_add(if sub { -amount } else { amount }))
    } else {
        None
    };
    frame.set_register(dst, alias)
}

// These integer encodings need no numeric semantics for a frame proof.
// Loads have no writeback, and scalar operations here cannot target SP.
fn extra_data(frame: &mut Frame, word: u32) -> Option<Check<()>> {
    let register = (word & 31) as u8;
    let base = ((word >> 5) & 31) as u8;
    let size = 1 << (word >> 30);
    let load = word & (1 << 22) != 0;
    if word & 0xffc0_0000 == 0xa940_0000 {
        let second = ((word >> 10) & 31) as u8;
        if register == second || register == base || second == base {
            return Some(Err("paired load overlaps its base or destination".into()));
        }
        let offset = i64::from((word << 10) as i32 >> 25) * 8;
        return Some(
            frame
                .access(register, base, offset, 8, true)
                .and_then(|()| frame.access(second, base, offset + 8, 8, true)),
        );
    }
    if matches!(word & 0x3fc0_0000, 0x3900_0000 | 0x3940_0000) {
        let offset = i64::from((word >> 10) & 0xfff) * size;
        return Some(frame.access(register, base, offset, size, load));
    }
    if matches!(word & 0x3fe0_0c00, 0x3800_0000 | 0x3840_0000) {
        let offset = i64::from((word << 11) as i32 >> 23);
        return Some(frame.access(register, base, offset, size, load));
    }
    if word & 0x3fe0_fc00 == 0x3860_7800 {
        return Some(frame.set_register(register, None));
    }
    if word & 0xffe0_8000 == 0x9b00_0000
        || word & 0xffe0_fc00 == 0x9bc0_7c00
        || word & 0x1f00_0000 == 0x0a00_0000
    {
        return Some(frame.set_register(register, None));
    }
    None
}

pub(crate) fn check(text: &[u8], range: Range<usize>, trap: usize) -> Check<Vec<usize>> {
    if !range.start.is_multiple_of(4)
        || !trap.is_multiple_of(4)
        || range.end > trap
        || !text
            .get(trap..)
            .is_some_and(|tail| tail.starts_with(&0xd420_0000_u32.to_le_bytes()))
    {
        return Err("invalid return-frame range or canonical trap".into());
    }
    let body = text
        .get(range.clone())
        .filter(|bytes| !bytes.is_empty() && bytes.len().is_multiple_of(4))
        .ok_or("invalid return-frame body")?;
    let trap = trap
        .checked_sub(range.start)
        .ok_or("invalid return-frame trap")?
        / 4;
    let words = body.as_chunks::<4>().0;
    let mut pending = vec![(0, Frame::ENTRY)];
    let mut seen = vec![None::<Frame>; words.len()];
    let mut calls = Vec::new();
    while let Some((pc, mut frame)) = pending.pop() {
        let slot = seen
            .get_mut(pc)
            .ok_or("execution leaves its return-frame body")?;
        if let Some(prior) = slot {
            if !prior.join(frame)? {
                continue;
            }
            frame = *prior;
        } else {
            *slot = Some(frame);
        }
        let word = u32::from_le_bytes(words[pc]);
        let step = (|| -> Check<bool> {
            match word {
                0xa9bf_7bfd => frame.save(16)?,
                0xa9be_7bfd => frame.save(32)?,
                0xa8c1_7bfd => frame.restore(16)?,
                0xa8c2_7bfd => frame.restore(32)?,
                _ if word & 0xfc00_0000 == 0x9400_0000 => {
                    if frame.sp % 16 != 0 {
                        return Err("misaligned direct-call frame boundary".into());
                    }
                    frame.incoming_link = false;
                    frame.aliases.fill(None);
                    calls.push(range.start + 4 * pc);
                }
                _ if let Some(result) = extra_data(&mut frame, word) => result?,
                _ => match decode_linked_branching(
                    word,
                    pc,
                    words.len(),
                    Some(trap),
                    BranchMode::AllowBackEdges,
                )? {
                    Instruction::Return => {
                        if !frame.restored() {
                            return Err(
                                "return does not restore the entry SP, frame pointer and X30"
                                    .into(),
                            );
                        }
                        return Ok(false);
                    }
                    Instruction::Trap => return Ok(false),
                    Instruction::Branch { target, test } => {
                        pending.push((target, frame));
                        if matches!(test, BranchTest::Always) {
                            return Ok(false);
                        }
                    }
                    Instruction::Arithmetic {
                        dst,
                        left,
                        right,
                        width,
                        sub,
                        flags,
                    } => {
                        arithmetic(&mut frame, dst, left, right, width, sub, flags)?;
                    }
                    Instruction::Stack {
                        register,
                        base,
                        offset,
                        load,
                    } => {
                        frame.access(register, base, offset, 8, load)?;
                    }
                    Instruction::StackOperand { register, load } => {
                        if load {
                            frame.access(register, 31, 0, 8, true)?;
                            frame.set_sp(frame.sp.checked_add(16).ok_or("stack pop overflows")?)?;
                        } else {
                            frame
                                .set_sp(frame.sp.checked_sub(16).ok_or("stack push overflows")?)?;
                            frame.access(register, 31, 0, 8, false)?;
                        }
                    }
                    Instruction::Move { dst, src, width } => {
                        let alias = if width == 64 && src != 31 {
                            frame.address(src)
                        } else {
                            None
                        };
                        frame.set_register(dst, alias)?;
                    }
                    Instruction::Wide { dst, .. }
                    | Instruction::Shift { dst, .. }
                    | Instruction::ShiftLeft { dst, .. }
                    | Instruction::SignExtend { dst, .. }
                    | Instruction::SignedDivide { dst, .. }
                    | Instruction::MultiplySubtract { dst, .. }
                    | Instruction::Select { dst, .. }
                    | Instruction::Set { dst, .. } => frame.set_register(dst, None)?,
                    Instruction::AndLow(mask) => frame.set_register(mask.dst, None)?,
                    _ => return Err("unadmitted frame instruction".into()),
                },
            }
            Ok(true)
        })();
        if step.map_err(|error| format!("{error} at +{:#x} ({word:#010x})", pc * 4))? {
            pending.push((pc + 1, frame));
        }
    }
    calls.sort_unstable();
    calls.dedup();
    Ok(calls)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frame(body: &str) -> Check<Vec<usize>> {
        let encoding = crate::asm::assemble(&format!(
            ".text\n.globl _main\n_main:\n{body}\nLleaf:\n    ret\nLtrap:\n    brk #0\n"
        ))?;
        let trap = encoding.text.len() - 4;
        check(&encoding.text, 0..trap - 4, trap)
    }

    const SAFE: &str = "    stp x29, x30, [sp, #-16]!
    mov x29, sp
    sub sp, sp, #16
    str x0, [sp]
    bl Lleaf
    ldr x2, [sp]
    mov sp, x29
    ldp x29, x30, [sp], #16
    ret";

    #[test]
    fn direct_call_requires_restoring_the_incoming_link() {
        assert_eq!(frame(SAFE).unwrap(), [16]);
        let missing = "    bl Lleaf\n    ret";
        assert!(frame(missing).unwrap_err().contains("does not restore"));
        let clobbered = SAFE.replace("str x0, [sp]", "str x0, [x29, #8]");
        assert!(
            frame(&clobbered)
                .unwrap_err()
                .contains("overlaps the saved")
        );
        let unknown_sp = SAFE.replace("sub sp, sp, #16", "add sp, x0, #0");
        assert!(frame(&unknown_sp).unwrap_err().contains("unknown register"));
        let out_of_frame = SAFE.replace("str x0, [sp]", "str x0, [x29, #16]");
        assert!(
            frame(&out_of_frame)
                .unwrap_err()
                .contains("crosses the current")
        );
    }

    #[test]
    fn computed_stack_aliases_are_confined_and_forgotten_at_calls() {
        let local = SAFE.replace("str x0, [sp]", "sub x10, x29, #16\n    str x0, [x10]");
        assert_eq!(frame(&local).unwrap(), [20]);
        let clobber = local.replace("sub x10, x29, #16", "add x10, x29, #8");
        assert!(frame(&clobber).unwrap_err().contains("overlaps the saved"));
        let stale = local.replace("ldr x2, [sp]", "str x0, [x10]");
        assert!(
            frame(&stale)
                .unwrap_err()
                .contains("outside the local stack model")
        );
    }

    #[test]
    fn paths_that_call_and_skip_a_call_can_share_the_restore() {
        let share = SAFE.replace(
            "    bl Lleaf\n",
            "    cbz x0, Lfinish\n    bl Lleaf\nLfinish:\n",
        );
        assert_eq!(frame(&share).unwrap(), [20]);
        let skip = SAFE.replace(
            "    ldp x29, x30, [sp], #16\n",
            "    cbz x0, Lskip_restore\n    ldp x29, x30, [sp], #16\nLskip_restore:\n",
        );
        assert!(frame(&skip).is_err());
    }
}
