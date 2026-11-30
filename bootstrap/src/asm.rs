// Copyright Bret Taylor

//! Encode the closed AArch64 assembly dialect emitted by both bootstraps.

use std::collections::BTreeMap;

type Check<T> = Result<T, String>;

pub struct ObjectCode {
    pub text: Vec<u8>,
    pub entry_offset: u32,
    pub external_calls: Vec<ExternalCall>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct ExternalCall {
    pub offset: u32,
    pub symbol: String,
}

pub fn assemble(text: &str) -> Check<ObjectCode> {
    assemble_with_labels(text).map(|(object, _)| object)
}

pub fn assemble_with_labels(text: &str) -> Check<(ObjectCode, BTreeMap<&str, u32>)> {
    let mut labels = Labels::default();
    let mut instructions = Vec::new();
    let mut in_text = false;
    let mut global_main = false;

    for (index, source) in text.lines().enumerate() {
        let line = source
            .split_once("//")
            .map_or(source, |(code, _)| code)
            .trim();
        if line.is_empty() {
            continue;
        }
        let location = index + 1;
        let offset = instruction_offset(instructions.len())?;
        let result = if line == ".text" && !in_text {
            in_text = true;
            Ok(())
        } else if !in_text {
            Err("expected a .text section".into())
        } else if line == ".globl _main" && !global_main {
            global_main = true;
            Ok(())
        } else if line == ".p2align 2" {
            // Every instruction is four bytes and the object section is
            // four-byte aligned. No padding is needed at these boundaries.
            Ok(())
        } else if let Some(label) = line.strip_suffix(':') {
            labels.define(label, offset)
        } else if line.starts_with('.') {
            Err(format!("unsupported directive {line:?}"))
        } else {
            instructions.push((location, line));
            Ok(())
        };
        result.map_err(|error| format!("assembly line {location}: {error}"))?;
    }

    let length = instruction_offset(instructions.len())?;
    let entry_offset = *labels.named.get("_main").ok_or("missing _main label")?;
    if !global_main || entry_offset >= length {
        return Err("the assembly must export a nonempty _main entry point".into());
    }
    labels.validate(length)?;
    let mut object = ObjectCode {
        text: Vec::with_capacity(length as usize),
        entry_offset,
        external_calls: Vec::new(),
    };
    for (location, line) in instructions {
        let offset = object.text.len() as u32;
        let instruction = encode(line, offset, &labels, &mut object.external_calls)
            .map_err(|error| format!("assembly line {location}: {error} in {line:?}"))?;
        object.text.extend(instruction.to_le_bytes());
    }
    Ok((object, labels.named))
}

fn instruction_offset(index: usize) -> Check<u32> {
    u32::try_from(index)
        .ok()
        .and_then(|index| index.checked_mul(4))
        .ok_or_else(|| "assembly text exceeds 4 GiB".into())
}

#[derive(Default)]
struct Labels<'a> {
    named: BTreeMap<&'a str, u32>,
    numeric: BTreeMap<u32, Vec<u32>>,
}

impl<'a> Labels<'a> {
    fn define(&mut self, label: &'a str, offset: u32) -> Check<()> {
        if let Some(number) = numeric_label(label) {
            self.numeric.entry(number).or_default().push(offset);
        } else if !valid_label(label) {
            return Err(format!("invalid label {label:?}"));
        } else if self.named.insert(label, offset).is_some() {
            return Err(format!("duplicate label {label}"));
        }
        Ok(())
    }

    fn validate(&self, length: u32) -> Check<()> {
        if let Some((label, _)) = self.named.iter().find(|(_, offset)| **offset >= length) {
            return Err(format!("label {label} does not name an instruction"));
        }
        if let Some((label, _)) = self
            .numeric
            .iter()
            .find(|(_, offsets)| offsets.last().is_some_and(|offset| *offset >= length))
        {
            return Err(format!(
                "numeric label {label} does not name an instruction"
            ));
        }
        Ok(())
    }

    fn lookup(&self, label: &str, pc: u32) -> Option<u32> {
        if let Some(target) = self.named.get(label) {
            return Some(*target);
        }
        let (number, forward) = if let Some(number) = label.strip_suffix('f') {
            (number, true)
        } else {
            (label.strip_suffix('b')?, false)
        };
        let offsets = self.numeric.get(&numeric_label(number)?)?;
        // A label immediately preceding a branch has that branch's offset.
        // Every subsequent label is at least one instruction farther on.
        let after = offsets.partition_point(|offset| *offset <= pc);
        let target = if forward {
            after
        } else {
            after.checked_sub(1)?
        };
        offsets.get(target).copied()
    }

    fn require(&self, label: &str, pc: u32) -> Check<u32> {
        self.lookup(label, pc)
            .ok_or_else(|| format!("unknown branch target {label}"))
    }
}

fn numeric_label(label: &str) -> Option<u32> {
    label
        .bytes()
        .all(|byte| byte.is_ascii_digit())
        .then(|| label.parse().ok())
        .flatten()
}

fn valid_label(label: &str) -> bool {
    label
        .bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && label
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

fn encode(
    line: &str,
    offset: u32,
    labels: &Labels<'_>,
    externals: &mut Vec<ExternalCall>,
) -> Check<u32> {
    let (opcode, operands) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
    let args = operands_of(operands)?;
    match (opcode, args.as_slice()) {
        ("ret", []) => Ok(0xd65f_03c0),
        ("brk", [imm]) => Ok(0xd420_0000 | (unsigned(immediate(imm)?, 16)? << 5)),
        ("mov", [dst, src]) => move_value(register(dst)?, src),
        ("movz" | "movk", [dst, value, rest @ ..]) => {
            move_wide(opcode == "movk", register(dst)?, value, rest)
        }
        ("add" | "adds" | "sub" | "subs", [dst, first, second, rest @ ..]) => add_sub(
            opcode.starts_with("sub"),
            opcode.ends_with('s'),
            register(dst)?,
            register(first)?,
            second,
            rest,
        ),
        ("cmp", [first, second]) => {
            let first = register(first)?;
            add_sub(true, true, Reg::zero(first.width), first, second, &[])
        }
        ("sbfm", [dst, src, first, last]) => {
            let [dst, src] = data_registers([dst, src])?;
            let first = unsigned(immediate(first)?, dst.width.shift_bits())?;
            let last = unsigned(immediate(last)?, dst.width.shift_bits())?;
            Ok(dst.width.sf()
                | 0x1300_0000
                | (dst.width.sf() >> 9)
                | first << 16
                | last << 10
                | src.rn()
                | dst.id)
        }
        ("lsr", [dst, src, shift]) => {
            let [dst, src] = data_registers([dst, src])?;
            let shift = unsigned(immediate(shift)?, dst.width.shift_bits())?;
            let width = dst.width.bits();
            let n = dst.width.sf() >> 9;
            Ok(dst.width.sf()
                | 0x5300_0000
                | n
                | shift << 16
                | (width - 1) << 10
                | src.rn()
                | dst.id)
        }
        ("and", [dst, src, mask]) if mask.starts_with('#') => {
            let [dst, src] = data_registers([dst, src])?;
            let mask = u64::try_from(immediate(mask)?).map_err(|_| "negative AND mask")?;
            let bits = mask.trailing_ones();
            if dst.id == 31
                || src.id == 31
                || bits == 0
                || bits >= dst.width.bits()
                || mask != (1_u64 << bits) - 1
            {
                return Err("AND requires ordinary registers and a nonempty low-bit mask".into());
            }
            Ok(dst.width.sf()
                | 0x1200_0000
                | (dst.width.sf() >> 9)
                | (bits - 1) << 10
                | src.rn()
                | dst.id)
        }
        ("and" | "orr" | "eor" | "lslv" | "lsrv" | "asrv", [dst, first, second]) => {
            let [dst, first, second] = data_registers([dst, first, second])?;
            let base = match opcode {
                "and" => 0x0a00_0000,
                "orr" => 0x2a00_0000,
                "eor" => 0x4a00_0000,
                "lslv" => 0x1ac0_2000,
                "lsrv" => 0x1ac0_2400,
                "asrv" => 0x1ac0_2800,
                _ => unreachable!(),
            };
            Ok(dst.width.sf() | base | second.rm() | first.rn() | dst.id)
        }
        ("csel", [dst, first, second, condition]) => {
            let [dst, first, second] = data_registers([dst, first, second])?;
            Ok(dst.width.sf()
                | 0x1a80_0000
                | second.rm()
                | cond(condition)? << 12
                | first.rn()
                | dst.id)
        }
        ("cset", [dst, condition]) => {
            let dst = register(dst)?.data()?;
            Ok(dst.width.sf() | 0x1a9f_07e0 | (cond(condition)? ^ 1) << 12 | dst.id)
        }
        ("umulh" | "smulh" | "mul" | "udiv" | "sdiv", [dst, first, second]) => {
            let [dst, first, second] = data_registers([dst, first, second])?;
            let base = match opcode {
                "umulh" if dst.width == Width::X => 0x1bc0_7c00,
                "smulh" if dst.width == Width::X => 0x1b40_7c00,
                "umulh" | "smulh" => return Err("multiply-high requires 64-bit registers".into()),
                "mul" => 0x1b00_7c00,
                "udiv" => 0x1ac0_0800,
                "sdiv" => 0x1ac0_0c00,
                _ => unreachable!(),
            };
            Ok(dst.width.sf() | base | second.rm() | first.rn() | dst.id)
        }
        ("msub", [dst, first, second, addend]) => {
            let [dst, first, second, addend] = data_registers([dst, first, second, addend])?;
            Ok(dst.width.sf() | 0x1b00_8000 | second.rm() | addend.id << 10 | first.rn() | dst.id)
        }
        ("ldr" | "ldrb" | "ldrh" | "str" | "strb" | "strh", [dst, address, rest @ ..]) => {
            load_store(opcode, register(dst)?.data()?, address, rest)
        }
        ("ldp" | "stp", [first, second, address, rest @ ..]) => {
            let [first, second] = data_registers([first, second])?;
            pair(opcode == "ldp", first, second, address, rest)
        }
        ("ldar" | "stlr", [data, address]) => {
            let data = register(data)?.data()?;
            let address = address
                .strip_prefix('[')
                .and_then(|base| base.strip_suffix(']'))
                .ok_or("atomic loads and stores require one address register")?;
            let base = register(address)?.data()?;
            if data.width != Width::X || base.width != Width::X || base.id == 31 {
                return Err("atomic instruction requires X registers".into());
            }
            let operation = if opcode == "ldar" {
                0xc8df_fc00
            } else {
                0xc89f_fc00
            };
            Ok(operation | base.rn() | data.id)
        }
        ("blr", [target]) => {
            let target = register(target)?.data()?;
            if target.width != Width::X || target.id == 31 {
                return Err("blr requires a callable X register".into());
            }
            Ok(0xd63f_0000 | target.rn())
        }
        ("adr", [dst, label]) => {
            let dst = register(dst)?.data()?;
            if dst.width != Width::X || dst.id == 31 {
                return Err("adr requires an X register".into());
            }
            let target = labels.require(label, offset)?;
            let bits = signed(i64::from(target) - i64::from(offset), 21)?;
            Ok(0x1000_0000 | (bits & 3) << 29 | (bits >> 2) << 5 | dst.id)
        }
        ("b" | "bl", [label]) => {
            let link = opcode == "bl";
            let displacement = if let Some(target) = labels.lookup(label, offset) {
                branch_offset(offset, target, 26)?
            } else if link
                && (crate::host::Import::from_symbol(label).is_some()
                    || crate::linux_runtime::Binding::for_symbol(label).is_some())
            {
                externals.push(ExternalCall {
                    offset,
                    symbol: (*label).into(),
                });
                0
            } else {
                return Err(format!("unknown branch target {label}"));
            };
            Ok(0x1400_0000 | u32::from(link) << 31 | displacement)
        }
        (opcode, [label]) if opcode.starts_with("b.") => {
            let condition = cond(&opcode[2..])?;
            let target = labels.require(label, offset)?;
            Ok(0x5400_0000 | branch_offset(offset, target, 19)? << 5 | condition)
        }
        ("cbz" | "cbnz", [src, label]) => {
            let src = register(src)?.data()?;
            let target = labels.require(label, offset)?;
            Ok(src.width.sf()
                | 0x3400_0000
                | u32::from(opcode == "cbnz") << 24
                | branch_offset(offset, target, 19)? << 5
                | src.id)
        }
        _ => Err(format!(
            "unsupported instruction or operand count for {opcode}"
        )),
    }
}

fn branch_offset(from: u32, target: u32, bits: u32) -> Check<u32> {
    signed((i64::from(target) - i64::from(from)) / 4, bits)
        .map_err(|_| "branch target is out of range".into())
}

fn cond(name: &str) -> Check<u32> {
    match name {
        "eq" => Ok(0),
        "ne" => Ok(1),
        "hs" | "cs" => Ok(2),
        "lo" | "cc" => Ok(3),
        "mi" => Ok(4),
        "pl" => Ok(5),
        "vs" => Ok(6),
        "vc" => Ok(7),
        "hi" => Ok(8),
        "ls" => Ok(9),
        "ge" => Ok(10),
        "lt" => Ok(11),
        "gt" => Ok(12),
        "le" => Ok(13),
        _ => Err(format!("unsupported condition {name:?}")),
    }
}

fn operands_of(text: &str) -> Check<Vec<&str>> {
    let text = text.trim();
    if text.is_empty() {
        return Ok(Vec::new());
    }
    let mut operands = Vec::new();
    let mut start = 0;
    let mut bracket = false;
    for (index, byte) in text.bytes().enumerate() {
        match byte {
            b'[' if !bracket => bracket = true,
            b']' if bracket => bracket = false,
            b'[' | b']' => return Err("invalid brackets in operands".into()),
            b',' if !bracket => {
                operands.push(text[start..index].trim());
                start = index + 1;
            }
            _ => {}
        }
    }
    operands.push(text[start..].trim());
    if bracket || operands.contains(&"") {
        return Err("incomplete operand list".into());
    }
    Ok(operands)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Width {
    W,
    X,
}

impl Width {
    fn bits(self) -> u32 {
        match self {
            Self::W => 32,
            Self::X => 64,
        }
    }

    fn sf(self) -> u32 {
        u32::from(self == Self::X) << 31
    }

    fn shift_bits(self) -> u32 {
        self.bits().trailing_zeros()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    General,
    Stack,
    Zero,
}

#[derive(Clone, Copy)]
struct Reg {
    id: u32,
    width: Width,
    kind: Kind,
}

impl Reg {
    fn zero(width: Width) -> Self {
        Self {
            id: 31,
            width,
            kind: Kind::Zero,
        }
    }

    fn rm(self) -> u32 {
        self.id << 16
    }

    fn rn(self) -> u32 {
        self.id << 5
    }

    fn data(self) -> Check<Self> {
        if self.kind == Kind::Stack {
            Err("stack pointer is not a data register".into())
        } else {
            Ok(self)
        }
    }

    fn base(self) -> Check<Self> {
        if self.width != Width::X || self.kind == Kind::Zero {
            Err("address base must be a 64-bit register or sp".into())
        } else {
            Ok(self)
        }
    }
}

fn register(name: &str) -> Check<Reg> {
    let (id, width, kind) = match name {
        "sp" => (31, Width::X, Kind::Stack),
        "wsp" => (31, Width::W, Kind::Stack),
        "xzr" => (31, Width::X, Kind::Zero),
        "wzr" => (31, Width::W, Kind::Zero),
        _ => {
            let width = match name.as_bytes().first() {
                Some(b'x') => Width::X,
                Some(b'w') => Width::W,
                _ => return Err(format!("invalid register {name:?}")),
            };
            let id = name[1..]
                .parse()
                .ok()
                .filter(|id| *id < 31)
                .ok_or_else(|| format!("invalid register {name:?}"))?;
            (id, width, Kind::General)
        }
    };
    Ok(Reg { id, width, kind })
}

fn data_registers<const N: usize>(names: [&str; N]) -> Check<[Reg; N]> {
    let first = register(names[0])?.data()?;
    let mut values = [first; N];
    for (dst, name) in values.iter_mut().zip(names).skip(1) {
        *dst = register(name)?.data()?;
        same_width(first, *dst)?;
    }
    Ok(values)
}

fn same_width(first: Reg, second: Reg) -> Check<()> {
    if first.width != second.width {
        Err("registers must have the same width".into())
    } else {
        Ok(())
    }
}

fn immediate(text: &str) -> Check<i64> {
    text.strip_prefix('#')
        .and_then(|number| number.parse().ok())
        .ok_or_else(|| format!("expected a decimal immediate, found {text:?}"))
}

fn unsigned(value: i64, bits: u32) -> Check<u32> {
    if (0..(1_i64 << bits)).contains(&value) {
        Ok(value as u32)
    } else {
        Err(format!(
            "immediate {value} does not fit {bits} unsigned bits"
        ))
    }
}

fn signed(value: i64, bits: u32) -> Check<u32> {
    let bound = 1_i64 << (bits - 1);
    if (-bound..bound).contains(&value) {
        Ok((value as u32) & ((1_u32 << bits) - 1))
    } else {
        Err(format!("immediate {value} does not fit {bits} signed bits"))
    }
}

fn optional_lsl(args: &[&str]) -> Check<i64> {
    match args {
        [] => Ok(0),
        [shift] => immediate(
            shift
                .strip_prefix("lsl ")
                .ok_or("expected an lsl shift")?
                .trim(),
        ),
        _ => Err("expected at most one lsl shift".into()),
    }
}

fn move_wide(keep: bool, dst: Reg, value: &str, rest: &[&str]) -> Check<u32> {
    let dst = dst.data()?;
    let value = unsigned(immediate(value)?, 16)?;
    let shift = optional_lsl(rest)?;
    if !(0..i64::from(dst.width.bits())).contains(&shift) || shift % 16 != 0 {
        return Err("wide move shift must be a multiple of 16 within register width".into());
    }
    let shift = shift as u32 / 16;
    Ok(dst.width.sf() | 0x5280_0000 | u32::from(keep) << 29 | shift << 21 | value << 5 | dst.id)
}

fn move_value(dst: Reg, src: &str) -> Check<u32> {
    if src.starts_with('#') {
        return move_wide(false, dst, src, &[]);
    }
    let src = register(src)?;
    same_width(dst, src)?;
    if dst.kind == Kind::Stack || src.kind == Kind::Stack {
        if dst.kind == Kind::Zero || src.kind == Kind::Zero {
            return Err("stack pointer moves cannot use a zero register".into());
        }
        Ok(dst.width.sf() | 0x1100_0000 | src.rn() | dst.id)
    } else {
        Ok(dst.width.sf() | 0x2a00_03e0 | src.rm() | dst.id)
    }
}

fn add_sub(
    sub: bool,
    flags: bool,
    dst: Reg,
    first: Reg,
    second: &str,
    rest: &[&str],
) -> Check<u32> {
    same_width(dst, first)?;
    let shift = optional_lsl(rest)?;
    let common =
        dst.width.sf() | u32::from(sub) << 30 | u32::from(flags) << 29 | first.rn() | dst.id;
    if second.starts_with('#') {
        stack_arithmetic(dst, first, flags)?;
        if !matches!(shift, 0 | 12) {
            return Err("add/sub immediate permits only lsl #12".into());
        }
        let value = unsigned(immediate(second)?, 12)?;
        return Ok(common | 0x1100_0000 | u32::from(shift == 12) << 22 | value << 10);
    }

    let second = register(second)?.data()?;
    same_width(dst, second)?;
    if dst.kind == Kind::Stack || first.kind == Kind::Stack {
        stack_arithmetic(dst, first, flags)?;
        if !(0..=4).contains(&shift) {
            return Err("extended add/sub shift must be in 0 through 4".into());
        }
        let option = if dst.width == Width::X { 3 } else { 2 };
        Ok(common | 0x0b20_0000 | second.rm() | option << 13 | (shift as u32) << 10)
    } else {
        let shift = unsigned(shift, dst.width.shift_bits())?;
        Ok(common | 0x0b00_0000 | second.rm() | shift << 10)
    }
}

fn stack_arithmetic(dst: Reg, first: Reg, flags: bool) -> Check<()> {
    if first.kind == Kind::Zero || dst.kind == if flags { Kind::Stack } else { Kind::Zero } {
        Err("register is unavailable for this stack add/sub form".into())
    } else {
        Ok(())
    }
}

enum Address {
    Offset(i64),
    Indexed(Reg, Option<i64>),
    Before(i64),
    After(i64),
}

fn parse_address(text: &str, rest: &[&str]) -> Check<(Reg, Address)> {
    let (text, before) = text
        .strip_suffix('!')
        .map_or((text, false), |text| (text, true));
    let text = text
        .strip_prefix('[')
        .and_then(|text| text.strip_suffix(']'))
        .ok_or("expected a bracketed address")?;
    let operands = operands_of(text)?;
    match (operands.as_slice(), rest, before) {
        ([base], [], false) => Ok((register(base)?.base()?, Address::Offset(0))),
        ([base], [after], false) => {
            Ok((register(base)?.base()?, Address::After(immediate(after)?)))
        }
        ([base, offset], [], true) => {
            Ok((register(base)?.base()?, Address::Before(immediate(offset)?)))
        }
        ([base, offset], [], false) if offset.starts_with('#') => {
            Ok((register(base)?.base()?, Address::Offset(immediate(offset)?)))
        }
        ([base, offset, shift @ ..], [], false) => {
            let index = register(offset)?.data()?;
            if index.width != Width::X {
                return Err("indexed address requires a 64-bit index".into());
            }
            let shift = if shift.is_empty() {
                None
            } else {
                Some(optional_lsl(shift)?)
            };
            Ok((register(base)?.base()?, Address::Indexed(index, shift)))
        }
        _ => Err("unsupported address form".into()),
    }
}

fn scale_offset(offset: i64, scale: u32) -> Check<i64> {
    if offset % (1 << scale) != 0 {
        return Err("address offset is not a multiple of access size".into());
    }
    Ok(offset >> scale)
}

fn writeback(base: Reg, data: Reg) -> Check<()> {
    if base.kind != Kind::Stack && base.id == data.id {
        Err("address writeback overlaps data register".into())
    } else {
        Ok(())
    }
}

fn load_store(opcode: &str, data: Reg, text: &str, rest: &[&str]) -> Check<u32> {
    let (base, address) = parse_address(text, rest)?;
    let scale = match opcode {
        "ldrb" | "strb" if data.width == Width::W => 0,
        "ldrh" | "strh" if data.width == Width::W => 1,
        "ldr" | "str" if data.width == Width::W => 2,
        "ldr" | "str" => 3,
        _ => return Err("access requires a 32-bit data register".into()),
    };
    let load = u32::from(opcode.starts_with("ld"));
    let common = scale << 30 | load << 22 | base.rn() | data.id;
    let code = match address {
        Address::Offset(offset) => 0x3900_0000 | unsigned(scale_offset(offset, scale)?, 12)? << 10,
        Address::Before(offset) | Address::After(offset) => {
            writeback(base, data)?;
            let mode = if matches!(address, Address::Before(_)) {
                0x0c00
            } else {
                0x0400
            };
            0x3800_0000 | signed(offset, 9)? << 12 | mode
        }
        Address::Indexed(index, shift) => {
            let scaled = match shift {
                None => false,
                Some(shift) if shift == i64::from(scale) => true,
                Some(0) => false,
                Some(_) => {
                    return Err("indexed offset shift must be zero or log2(access size)".into());
                }
            };
            0x3820_6800 | index.rm() | u32::from(scaled) << 12
        }
    };
    Ok(common | code)
}

fn pair(load: bool, first: Reg, second: Reg, text: &str, rest: &[&str]) -> Check<u32> {
    let (base, address) = parse_address(text, rest)?;
    if load && first.id == second.id {
        return Err("paired load requires distinct data registers".into());
    }
    let (mode, offset) = match address {
        Address::Offset(offset) => (0x2900_0000, offset),
        Address::Before(offset) => (0x2980_0000, offset),
        Address::After(offset) => (0x2880_0000, offset),
        Address::Indexed(..) => return Err("paired access requires an immediate offset".into()),
    };
    if !matches!(address, Address::Offset(_)) {
        writeback(base, first)?;
        writeback(base, second)?;
    }
    let scale = if first.width == Width::X { 3 } else { 2 };
    let offset = signed(scale_offset(offset, scale)?, 7)?;
    Ok(first.width.sf()
        | mode
        | u32::from(load) << 22
        | offset << 15
        | second.id << 10
        | base.rn()
        | first.id)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEADER: &str = ".text\n.globl _main\n_main:\n";

    #[test]
    fn resolves_local_calls_and_records_external_relocations() {
        let program = format!(
            "{HEADER}    bl _getchar\n    bl Lhelper\n    bl _putchar\n    bl _write\nLhelper:\n    ret\n"
        );
        let code = assemble(&program).unwrap();
        let words: Vec<_> = code
            .text
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_le_bytes)
            .collect();
        assert_eq!(code.entry_offset, 0);
        assert_eq!(
            words,
            [
                0x9400_0000,
                0x9400_0003,
                0x9400_0000,
                0x9400_0000,
                0xd65f_03c0
            ]
        );
        assert_eq!(
            code.external_calls,
            [
                ExternalCall {
                    offset: 0,
                    symbol: "_getchar".into()
                },
                ExternalCall {
                    offset: 8,
                    symbol: "_putchar".into()
                },
                ExternalCall {
                    offset: 12,
                    symbol: "_write".into()
                },
            ]
        );
    }

    #[test]
    fn resolves_repeated_numeric_labels_by_direction() {
        let program = format!("{HEADER}1:\n b 1b\n b 1f\n b 1b\n1:\n b 1b\n b 1f\n1:\n ret\n");
        let code = assemble(&program).unwrap();
        let words: Vec<_> = code
            .text
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_le_bytes)
            .collect();
        assert_eq!(
            words,
            [
                0x1400_0000,
                0x1400_0002,
                0x17ff_fffe,
                0x1400_0000,
                0x1400_0001,
                0xd65f_03c0
            ]
        );
    }

    #[test]
    fn refuses_malformed_and_out_of_range_operands() {
        for instruction in [
            "b Lmissing",
            "b 1f",
            "b 1b",
            "bl _unlisted",
            "mov xzr, sp",
            "movk w0, #1, lsl #32",
            "add x0, x0, #4096",
            "subs sp, sp, #1",
            "lsr x0, x1, #64",
            "ldp x0, x0, [sp], #16",
            "str x0, [x0], #8",
            "str x0, [sp, #7]",
            "ldrb x0, [sp]",
            "ldr x0, [sp, x1, lsl #2]",
            ".word 0",
        ] {
            assert!(
                assemble(&format!("{HEADER}{instruction}\n")).is_err(),
                "{instruction}"
            );
        }
        assert!(assemble(&format!("{HEADER}_main:\nret\n")).is_err());
        assert_eq!(branch_offset(1 << 20, 0, 19).unwrap(), 1 << 18);
        assert!(branch_offset((1 << 20) + 4, 0, 19).is_err());
        assert!(branch_offset(0, 1 << 20, 19).is_err());
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    #[test]
    fn matches_apple_assembler_for_codegen_instruction_forms() {
        use std::{fs, path::PathBuf, process::Command, time::SystemTime};

        const SOURCE: &str = r#"
.text
.globl _main
.p2align 2
_truss_function_0:
    ret
.p2align 2
_main:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    mov x9, #512
Lprobe:
    sub sp, sp, #1, lsl #12
    str xzr, [sp]
    subs x9, x9, #1
    b.ne Lprobe
1:
    sub sp, sp, #16
    cbz x0, 1f
    b.ne 1b
    b 1f
1:
    strb w0, [x9, #-1]!
    strh w0, [x9, #-2]!
    str w0, [x9, #-4]!
    str x0, [x9, #-8]!
    add x9, sp, #16
    movz x12, #43981
    movk x12, #4660, lsl #48
    add x12, sp, x12
    mov x1, x9
    str x0, [sp, #32760]
    ldr x0, [x12]
    str w0, [sp, #16]
    strh w0, [sp, #6]
    strb w0, [sp, #2]
    ldrb w0, [x9, x0, lsl #0]
    ldrh w0, [x9, x0, lsl #1]
    ldr w0, [x9, x0, lsl #2]
    ldr x0, [x9, x0, lsl #3]
    strb w0, [x9], #1
    strh w0, [x9], #2
    str w0, [x9], #4
    str x0, [x9], #8
    add x0, x9, x0, lsl #3
    adds x0, x9, x0
    b.lo Ldone
    sub x0, x9, x0
    subs x0, x9, x0
    b.hs Ldone
    lsr x10, x0, #32
    cbnz x0, Lprobe
    cbz x10, Ldone
    cmp x9, x0
    cset x0, hs
    cset x0, lo
    cset x0, ls
    cset x0, hi
    cset x0, eq
    cset x0, ne
    mul x0, x9, x0
    umulh x10, x9, x0
    udiv x0, x9, x0
    msub x0, x10, x0, x9
    and x0, x9, #255
    and w0, w0, #255
    bl _truss_function_0
    bl _getchar
    cmp w0, #0
    mov w9, #256
    csel w0, w0, w9, ge
    bl _putchar
    cmp w0, #0
    b.ge Ldone
    bl _write
    b Ldone
Ldone:
    mov w0, #0
    mov sp, x29
    ldp x29, x30, [sp], #16
    ret
    brk #0
"#;
        struct Fixture(PathBuf);
        impl Drop for Fixture {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let nonce = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let fixture = Fixture(
            std::env::temp_dir().join(format!("truss-assembler-{}-{nonce}", std::process::id())),
        );
        fs::create_dir(&fixture.0).unwrap();
        let source = fixture.0.join("reference.s");
        let object = fixture.0.join("reference.o");
        fs::write(&source, SOURCE).unwrap();
        let output = Command::new("/usr/bin/clang")
            .args(["-arch", "arm64", "-c"])
            .arg(source)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let object = fs::read(object).unwrap();
        let u32_at = |at| u32::from_le_bytes(object[at..at + 4].try_into().unwrap());
        assert_eq!(u32_at(0), 0xfeed_facf);
        // Clang places the segment command with its __text section first in
        // a relocatable single-section object.
        assert_eq!(u32_at(32), 0x19);
        let section = 32 + 72;
        assert_eq!(&object[section..section + 6], b"__text");
        let size =
            u64::from_le_bytes(object[section + 40..section + 48].try_into().unwrap()) as usize;
        let offset = u32_at(section + 48) as usize;
        let expected = &object[offset..offset + size];
        let actual = assemble(SOURCE).unwrap();
        assert_eq!(actual.entry_offset, 4);
        assert_eq!(actual.external_calls.len(), 3);
        assert_eq!(u32_at(section + 60), 3);
        assert_eq!(actual.text.len(), expected.len());
        for (index, (actual, expected)) in actual
            .text
            .as_chunks::<4>()
            .0
            .iter()
            .zip(expected.as_chunks::<4>().0)
            .enumerate()
        {
            assert_eq!(actual, expected, "instruction at offset {}", index * 4);
        }
    }
}
