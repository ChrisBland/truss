// Copyright Bret Taylor

//! Initial process argument storage for static ARM64 Linux ELF.

// The kernel supplies argc in the first stack word and argv immediately after
// it. The private scratch record lives above ordinary Truss stack frames.
// This static runtime owns TPIDR_EL0, independently of register allocation.
// Scoped threads inherit the pointer to the same immutable argument record.
pub(super) const ENTRY_PREFIX: &[u32] = &[
    0xf940_03e9, // ldr x9, [sp]
    0x9100_23ea, // add x10, sp, #8
    0xa9bf_2be9, // stp x9, x10, [sp, #-16]!
    0x9100_03e9, // mov x9, sp
    0xd51b_d049, // msr tpidr_el0, x9
];

// Preserve the private pointer-returning ABI consumed by the checked argc
// and bounded-copy adapters. Only those adapters use these relocations.
pub(super) const ARGC: &[u32] = &[
    0xd53b_d040, // mrs x0, tpidr_el0
    0xd65f_03c0, // ret
];

pub(super) const ARGV: &[u32] = &[
    0xd53b_d040, // mrs x0, tpidr_el0
    0x9100_2000, // add x0, x0, #8
    0xd65f_03c0, // ret
];
