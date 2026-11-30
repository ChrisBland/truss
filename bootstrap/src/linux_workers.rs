// Copyright Bret Taylor

//! Static Linux ARM64 worker operations behind the checked child ABI.

use super::fd::direct_syscall;

pub(super) const FORK: &[u32] = &[
    0xd280_0220, // mov x0, #17 (SIGCHLD only)
    0xd280_0001, // mov x1, #0 (retain the copied user stack)
    0xd280_0002, // mov x2, #0 (no parent TID pointer)
    0xd280_0003, // mov x3, #0 (no TLS override)
    0xd280_0004, // mov x4, #0 (no child TID pointer)
    0xd280_1b88, // mov x8, #220 (clone)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

// The caller guards pid and provides initialized status scratch. Retain its
// zero or WNOHANG option in x2 and omit the optional rusage in x3.
pub(super) const WAIT: &[u32] = &[
    0xd280_0003, // mov x3, #0
    0xd280_2088, // mov x8, #260 (wait4)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

// The checked caller guards the signed child PID and selects SIGTERM or SIGKILL.
pub(super) const TERMINATE: &[u32] = &direct_syscall(129);
pub(super) const IDENTITY: &[u32] = &direct_syscall(172);
pub(super) const PARENT: &[u32] = &direct_syscall(173);

pub(super) const BLOCK_TERMINATION: &[u32] = &[
    0xd100_43ff, // sub sp, sp, #16
    0xd288_0049, // mov x9, #16386 (SIGINT | SIGTERM)
    0xf900_03e9, // str x9, [sp]
    0xd280_0000, // mov x0, #0 (Linux SIG_BLOCK)
    0x9100_03e1, // mov x1, sp
    0xd280_0002, // mov x2, #0 (do not return the previous mask)
    0xd280_0103, // mov x3, #8 (kernel sigset size)
    0xd280_10e8, // mov x8, #135 (rt_sigprocmask)
    0xd400_0001, // svc #0
    0x9100_43ff, // add sp, sp, #16
    0xd65f_03c0, // ret
];

// The worker caller provides a private 16-byte stack slot. Linux writes one
// 8-byte mask there. Retain only the two termination bits on success.
pub(super) const TERMINATION_PENDING: &[u32] = &[
    0xaa00_03e9, // mov x9, x0 (caller scratch)
    0xd280_0101, // mov x1, #8
    0xd280_1108, // mov x8, #136 (rt_sigpending)
    0xd400_0001, // svc #0
    0xb500_00a0, // cbnz x0, done (return error without using the mask)
    0xb940_012a, // ldr w10, [x9]
    0x5288_004b, // mov w11, #16386 (SIGINT | SIGTERM)
    0x0a0b_014a, // and w10, w10, w11
    0xb900_012a, // str w10, [x9]
    0xd65f_03c0, // ret
];

pub(super) const PAUSE: &[u32] = &[
    0x5280_7d09, // mov w9, #1000
    0x1ac9_080a, // udiv w10, w0, w9 (seconds)
    0x1b09_814b, // msub w11, w10, w9, w0 (milliseconds remainder)
    0xd288_480c, // movz x12, #16960
    0xf2a0_01ec, // movk x12, #15, lsl #16 (1 million)
    0x9b0c_7d6b, // mul x11, x11, x12 (nanoseconds)
    0xa9bf_2fea, // stp x10, x11, [sp, #-16]!
    0x9100_03e0, // mov x0, sp
    0xd280_0001, // mov x1, #0 (omit the remaining time)
    0xd280_0ca8, // mov x8, #101 (nanosleep)
    0xd400_0001, // svc #0
    0x9100_43ff, // add sp, sp, #16
    0xd65f_03c0, // ret
];
