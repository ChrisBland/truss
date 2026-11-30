// Copyright Bret Taylor

//! Symbolic paths for exact linked UInt64 stores and cutpoint induction for fill.

use std::ops::Range;

use super::{
    Budget, Check, Linear, Path, Register, Relation, constrain_width, equal, implies, limit,
    number, restrict,
};
use crate::{
    core_derivation,
    ir::{Element, Function, Program, Ty},
    linked::PureImage,
    native_validate::{
        BranchMode, BranchTest, Instruction, MAX_NATIVE_WORDS, MAX_STEPS, Machine,
        decode_linked_branching, flag_condition, machine_arithmetic, machine_branch, machine_data,
    },
    verify_image::LinkedFunctions,
};

pub(crate) fn admits(function: &Function) -> bool {
    function.parameters == 1
        && matches!(
            function.locals.first(),
            Some(Ty::Slice {
                element: Element::Unsigned(64),
                mutable: true,
            })
        )
}

pub(crate) fn verify(
    image: &PureImage<'_>,
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
) -> Check<String> {
    let (helper, model) = core_derivation::check_fill_model(program, id)?;
    let root_range = linked.ranges.get(&id).ok_or("missing linked word fill")?;
    let helper_range = linked
        .ranges
        .get(&helper)
        .ok_or("missing linked word fill helper")?;
    let [call] = linked.calls[&id].as_slice() else {
        return Err("word fill requires one linked helper call".into());
    };
    if call.function != helper || !linked.calls[&helper].is_empty() {
        return Err("word fill helper graph differs from the approved source".into());
    }
    let helper_body = decode(image.text, helper_range, None)?;
    let body = decode(
        image.text,
        root_range,
        Some((call.offset, helper_range.start)),
    )?;
    let edges: Vec<_> = body
        .iter()
        .enumerate()
        .filter_map(|(pc, operation)| match operation {
            Operation::Core(Instruction::Branch { target, test }) if *target <= pc => {
                Some((*target, *test))
            }
            _ => None,
        })
        .collect();
    let [(head, BranchTest::Always)] = edges.as_slice() else {
        return Err("word fill requires one unconditional backward edge".into());
    };
    if *head == 0 {
        return Err("word fill loop lacks an entry segment".into());
    }

    let words = Words {
        length: Linear::symbol(0),
        index: Linear::symbol(1),
        cell: Linear::symbol(2),
    };
    // Address nonwrapping is a boundary premise. Compare indices as mathematical words.
    let entry = vec![
        words.length.clone(),
        number(i128::from(u64::MAX / 8)).sub(words.length.clone())?,
    ];
    let mut invariant = entry.clone();
    invariant.extend([words.index.clone(), words.remaining()?]);
    constrain_width(&mut invariant, &words.cell, 64)?;
    let mut budget = Budget(MAX_STEPS);
    let helper_stack = prove_helper(&helper_body, &words, &invariant, &mut budget)?;
    let stack = prove_loop(
        &body,
        *head,
        &words,
        entry,
        invariant,
        helper_stack,
        &mut budget,
    )?;
    let helper_name = &program.functions[helper].name;

    Ok(format!(
        "scope symbolic-length UInt64 slice fill, including linked helper {helper_name} at __text+{:#x}..{:#x}\n\
         claim loop entry, back edge, and exit establish termination, zero-filled extent, returned extent, no trap, ABI restoration, and unchanged storage outside the slice and private stack\n\
         helper claim one in-bounds UInt64 read followed by one zero write to the same cell, returning its old value\n\
         premises valid AArch64 call with X0 as the aligned slice base and X1 as its length, an exclusive live readable and writable initialized slice, representable 8 * length and base + 8 * length, {stack} aligned writable stack bytes disjoint from the slice, and ordinary uninterrupted execution\n\
         core-model-sha256 {model}\n",
        helper_range.start, helper_range.end,
    ))
}

pub(crate) fn verify_store(
    image: &PureImage<'_>,
    program: &Program,
    id: usize,
    linked: &LinkedFunctions,
) -> Check<String> {
    let model = core_derivation::check_publication_model(program, id)?;
    let range = linked
        .ranges
        .get(&id)
        .ok_or("missing linked vacancy store")?;
    let body = decode(image.text, range, None)?;
    let words = Words {
        length: Linear::symbol(0),
        index: Linear::symbol(1),
        cell: Linear::symbol(2),
    };
    let home = Linear::symbol(3);
    let distance = Linear::symbol(4);
    let mut path = vec![
        words.length.clone(),
        number(i128::from(u64::MAX / 8)).sub(words.length.clone())?,
        words.index.clone(),
        words.remaining()?.sub(number(1))?,
    ];
    for word in [&home, &distance, &words.cell] {
        constrain_width(&mut path, word, 64)?;
    }
    let mut entry = words.entry(path);
    for (register, word) in [
        (2, home),
        (3, distance),
        (4, words.index.clone()),
        (5, words.cell.clone()),
    ] {
        entry.write(register, Register::Scalar(word))?;
    }
    let outcomes = trace(&body, &words, entry, Segment::Store, &mut Budget(MAX_STEPS))?;
    for (exit, state) in &outcomes {
        if *exit != Exit::Return || state.accesses != 1 || !state.machine.restores_entry() {
            return Err("vacancy store must write exactly one cell and restore the ABI".into());
        }
    }
    let stack = peak(&outcomes)?;
    Ok(format!(
        "scope selected linked UInt64 vacancy store\n\
         claim one in-bounds UInt64 write of marker to buckets[at], all other cells unchanged, no trap, termination, and ABI restoration\n\
         premises valid AArch64 call with X0 as the aligned slice base, X1 as its length, X2 and X3 as the home and distance words, X4 as at and X5 as marker; at < length; live initialized exclusively borrowed storage; representable 8 * length and base + 8 * length; {stack} aligned writable stack bytes disjoint from the slice; ordinary uninterrupted execution\n\
         core-model-sha256 {model}\n",
    ))
}

#[derive(Clone, Copy)]
enum Operation {
    Core(Instruction),
    Call,
    Word {
        register: u8,
        base: u8,
        index: u8,
        load: bool,
    },
}

fn decode(
    text: &[u8],
    range: &Range<usize>,
    call: Option<(usize, usize)>,
) -> Check<Vec<Operation>> {
    let trap = text.len().checked_sub(4).ok_or("missing native trap")?;
    if !range.start.is_multiple_of(4)
        || !range.end.is_multiple_of(4)
        || range.end > trap
        || !trap.is_multiple_of(4)
        || text[trap..] != 0xd420_0000u32.to_le_bytes()
    {
        return Err("invalid word fill range or trap".into());
    }
    let words = text
        .get(range.clone())
        .ok_or("invalid word fill range")?
        .as_chunks::<4>()
        .0;
    if words.is_empty() || words.len() > MAX_NATIVE_WORDS {
        return Err("invalid word fill function size".into());
    }
    let branches = if call.is_some() {
        BranchMode::AllowBackEdges
    } else {
        BranchMode::ForwardOnly
    };
    words
        .iter()
        .enumerate()
        .map(|(pc, word)| {
            let word = u32::from_le_bytes(*word);
            if word & 0xfc00_0000 == 0x9400_0000 {
                let Some((offset, target)) = call else {
                    return Err("word fill helper must be acyclic and call-free".into());
                };
                let displacement = ((word << 6) as i32 >> 6) as isize * 4;
                let site = range.start + pc * 4;
                if pc * 4 != offset || site.checked_add_signed(displacement) != Some(target) {
                    return Err("word fill call does not enter its checked helper".into());
                }
                return Ok(Operation::Call);
            }
            if matches!(word & 0xffe0_fc00, 0xf860_7800 | 0xf820_7800) {
                return Ok(Operation::Word {
                    register: (word & 31) as u8,
                    base: ((word >> 5) & 31) as u8,
                    index: ((word >> 16) & 31) as u8,
                    load: word & 0x0040_0000 != 0,
                });
            }
            decode_linked_branching(
                word,
                pc,
                words.len(),
                Some((trap - range.start) / 4),
                branches,
            )
            .map(Operation::Core)
            .map_err(|err| {
                format!(
                    "word fill offset {:#x}, instruction {word:#010x}: {err}",
                    pc * 4
                )
            })
        })
        .collect()
}

struct Words {
    length: Linear,
    index: Linear,
    cell: Linear,
}

impl Words {
    fn remaining(&self) -> Check<Linear> {
        self.length.clone().sub(self.index.clone())
    }

    fn in_bounds(&self, machine: &Machine) -> Check<()> {
        if !implies(&machine.path, &self.remaining()?.sub(number(1))?)? {
            return Err("word fill index may exceed the slice extent".into());
        }
        Ok(())
    }

    fn address(&self, machine: &Machine, base: u8, index: u8) -> Check<()> {
        let Register::SliceAddress { view: 0, offset } = machine.read(base)? else {
            return Err("word fill access lacks its slice base".into());
        };
        if !equal(&machine.path, &offset, &number(0))?
            || !matches_word(machine, index, &self.index)?
        {
            return Err("word slice access targets the wrong cell".into());
        }
        self.in_bounds(machine)
    }

    fn entry(&self, path: Path) -> Machine {
        let mut registers = Machine::entry_registers();
        registers[0] = Register::SliceAddress {
            view: 0,
            offset: number(0),
        };
        registers[1] = Register::Scalar(self.length.clone());
        Machine {
            registers,
            sp: 0,
            stack: Default::default(),
            flags: None,
            path,
            calls: vec![],
        }
    }
}

fn matches_word(machine: &Machine, register: u8, value: &Linear) -> Check<bool> {
    equal(&machine.path, &machine.scalar(register, 64)?, value)
}

#[derive(Clone)]
struct Execution {
    machine: Machine,
    calls: u8,
    accesses: u8,
    stack: i64,
}

#[derive(Clone, Copy, PartialEq)]
enum Exit {
    Head,
    Return,
}

fn prove_helper(
    body: &[Operation],
    words: &Words,
    invariant: &Path,
    budget: &mut Budget,
) -> Check<i64> {
    let paths = restrict(invariant, &words.remaining()?, Relation::Gt)?;
    let [path] = paths.as_slice() else {
        return Err("word fill helper has no admitted inputs".into());
    };
    let mut entry = words.entry(path.clone());
    entry.write(2, Register::Scalar(words.index.clone()))?;
    let outcomes = trace(body, words, entry, Segment::Helper, budget)?;
    for (exit, state) in &outcomes {
        if *exit != Exit::Return
            || state.accesses != 2
            || !state.machine.restores_entry()
            || !matches_word(&state.machine, 0, &words.cell)?
        {
            return Err(
                "word fill helper must restore the ABI and return its old cell after a zero write"
                    .into(),
            );
        }
    }
    peak(&outcomes)
}

fn prove_loop(
    body: &[Operation],
    head: usize,
    words: &Words,
    entry: Path,
    invariant: Path,
    helper_stack: i64,
    budget: &mut Budget,
) -> Check<i64> {
    let outcomes = trace(
        body,
        words,
        words.entry(entry),
        Segment::Entry { head },
        budget,
    )?;
    let [(Exit::Head, state)] = outcomes.as_slice() else {
        return Err("word fill entry does not establish its loop head".into());
    };
    if !matches_word(&state.machine, 19, &number(0))? {
        return Err("word fill entry does not start at index zero".into());
    }
    let mut assumed = state.machine.clone();
    assumed.path = invariant;
    // Treat previous-iteration temporaries as unknown. Any read before a write
    // must use a word or callee-saved register established at the cutpoint.
    assumed.registers[..19].fill(Register::Uninitialized);
    assumed.registers[19] = Register::Scalar(words.index.clone());
    assumed.registers[30] = Register::Uninitialized;
    assumed.flags = None;
    let iterations = trace(
        body,
        words,
        assumed.clone(),
        Segment::Loop { head, helper_stack },
        budget,
    )?;
    let mut has_back_edge = false;
    let mut has_return = false;
    for (exit, state) in &iterations {
        let machine = &state.machine;
        match exit {
            Exit::Head => {
                words.in_bounds(machine)?;
                let next = words.index.clone().add(number(1))?;
                if state.calls != 1
                    || !matches_word(machine, 19, &next)?
                    || !implies(&machine.path, &words.length.clone().sub(next)?)?
                    || !same_frame(machine, &assumed)?
                {
                    return Err(
                        "word fill back edge must advance one cell and preserve its loop state"
                            .into(),
                    );
                }
                has_back_edge = true;
            }
            Exit::Return => {
                if state.calls != 0
                    || !machine.restores_entry()
                    || !equal(&machine.path, &words.index, &words.length)?
                    || !matches_word(machine, 0, &words.length)?
                {
                    return Err("word fill exit must return the extent at the end of the slice and restore the ABI".into());
                }
                has_return = true;
            }
        }
    }
    if !has_back_edge || !has_return {
        return Err("word fill proof did not cover both loop outcomes".into());
    }
    Ok(state.stack.max(peak(&iterations)?))
}

fn peak(outcomes: &[(Exit, Execution)]) -> Check<i64> {
    outcomes
        .iter()
        .map(|(_, state)| state.stack)
        .max()
        .ok_or_else(|| "word fill has no feasible outcomes".into())
}

fn same_frame(machine: &Machine, expected: &Machine) -> Check<bool> {
    if machine.sp != expected.sp {
        return Ok(false);
    }
    for (address, word) in &expected.stack {
        let Some(actual) = machine.stack.get(address) else {
            return Ok(false);
        };
        if !same_register(&machine.path, actual, word)? {
            return Ok(false);
        }
    }
    for (actual, expected) in machine.registers[20..30]
        .iter()
        .zip(&expected.registers[20..30])
    {
        if !same_register(&machine.path, actual, expected)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn same_register(path: &Path, actual: &Register, expected: &Register) -> Check<bool> {
    match (actual, expected) {
        (Register::Scalar(a), Register::Scalar(b)) => equal(path, a, b),
        (
            Register::SliceAddress { view: a, offset: x },
            Register::SliceAddress { view: b, offset: y },
        ) if a == b => equal(path, x, y),
        (Register::Address(a), Register::Address(b)) => Ok(a == b),
        (Register::CalleeSaved(a), Register::CalleeSaved(b)) => Ok(a == b),
        (Register::CallerFrame, Register::CallerFrame)
        | (Register::ReturnAddress, Register::ReturnAddress)
        | (Register::Uninitialized, Register::Uninitialized) => Ok(true),
        _ => Ok(false),
    }
}

#[derive(Clone, Copy)]
enum Segment {
    Entry { head: usize },
    Helper,
    Store,
    Loop { head: usize, helper_stack: i64 },
}

fn trace(
    body: &[Operation],
    words: &Words,
    machine: Machine,
    segment: Segment,
    budget: &mut Budget,
) -> Check<Vec<(Exit, Execution)>> {
    let (start, head) = match segment {
        Segment::Entry { head } => (0, Some(head)),
        Segment::Helper | Segment::Store => (0, None),
        Segment::Loop { head, .. } => (head, Some(head)),
    };
    let mut outcomes = Vec::new();
    let mut pending = vec![(
        start,
        true,
        Execution {
            machine,
            calls: 0,
            accesses: 0,
            stack: 0,
        },
    )];
    while let Some((pc, first, mut state)) = pending.pop() {
        budget.step()?;
        state.stack = state.stack.max(-state.machine.sp);
        if Some(pc) == head && !first {
            outcomes.push((Exit::Head, state));
            limit(&outcomes)?;
            continue;
        }
        let mut next = |at, execution| pending.push((at, false, execution));
        match *body
            .get(pc)
            .ok_or("word fill flow leaves its validated range")?
        {
            Operation::Word {
                register,
                base,
                index,
                load,
            } => {
                match segment {
                    Segment::Helper => {
                        words.address(&state.machine, base, index)?;
                        match (state.accesses, load) {
                            (0, true) => state
                                .machine
                                .write(register, Register::Scalar(words.cell.clone()))?,
                            (1, false) if matches_word(&state.machine, register, &number(0))? => {}
                            _ => {
                                return Err(
                                    "word fill helper must read one cell and write zero to it once"
                                        .into(),
                                );
                            }
                        }
                    }
                    Segment::Store => {
                        words.address(&state.machine, base, index)?;
                        if state.accesses != 0
                            || load
                            || !matches_word(&state.machine, register, &words.cell)?
                        {
                            return Err("vacancy store must write the supplied marker once".into());
                        }
                    }
                    _ => {
                        return Err(
                            "word fill operator accesses the slice outside its helper".into()
                        );
                    }
                }
                state.accesses += 1;
                next(pc + 1, state);
            }
            Operation::Core(Instruction::Return) => {
                outcomes.push((Exit::Return, state));
                limit(&outcomes)?;
            }
            Operation::Core(Instruction::Trap) => {
                return Err("word fill can reach a native trap".into());
            }
            Operation::Call => {
                let Segment::Loop { helper_stack, .. } = segment else {
                    return Err("word fill calls its helper outside the loop".into());
                };
                words.address(&state.machine, 0, 2)?;
                if state.calls != 0 || !matches_word(&state.machine, 1, &words.length)? {
                    return Err(
                        "word fill must call the checked helper once with the original slice"
                            .into(),
                    );
                }
                state.calls = 1;
                state.stack = state.stack.max(-state.machine.sp + helper_stack);
                state.machine.finish_call(Some(words.cell.clone()));
                next(pc + 1, state);
            }
            Operation::Core(Instruction::Branch { target, test }) => {
                for (truth, at) in [(false, pc + 1), (true, target)] {
                    for path in machine_branch(&state.machine, test, truth)? {
                        let mut path_state = state.clone();
                        path_state.machine.path = path;
                        next(at, path_state);
                    }
                }
            }
            Operation::Core(Instruction::Set { dst, condition }) => {
                for truth in [false, true] {
                    for path in flag_condition(&state.machine, condition, truth)? {
                        let mut path_state = state.clone();
                        path_state.machine.path = path;
                        path_state
                            .machine
                            .write(dst, Register::Scalar(number(i128::from(truth))))?;
                        next(pc + 1, path_state);
                    }
                }
            }
            Operation::Core(Instruction::Arithmetic {
                dst,
                left,
                right,
                width,
                sub,
                flags,
            }) => {
                for machine in
                    machine_arithmetic(state.machine.clone(), dst, left, right, width, sub, flags)?
                {
                    next(
                        pc + 1,
                        Execution {
                            machine,
                            ..state.clone()
                        },
                    );
                }
            }
            Operation::Core(instruction) => {
                machine_data(instruction, &mut state.machine)?;
                next(pc + 1, state);
            }
        }
        limit(&pending)?;
    }
    Ok(outcomes)
}
