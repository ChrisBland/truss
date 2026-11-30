// Copyright Bret Taylor

//! Linux ARM64 TCP syscall adapters for checked socket spans.

use super::fd::direct_syscall;

pub(super) const SOCKET: &[u32] = &[
    0x7100_081f, // cmp w0, #2
    0x5400_0060, // b.eq stream
    0x7100_281f, // cmp w0, #10
    0x5400_0121, // b.ne socket_invalid
    // stream:
    0x7100_043f, // cmp w1, #1
    0x5400_00e1, // b.ne socket_invalid
    0x3500_00c2, // cbnz w2, socket_invalid
    0x5281_0021, // mov w1, #0x801
    0x72a0_0101, // movk w1, #8, lsl #16
    0xd280_18c8, // mov x8, #198
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
    // socket_invalid:
    0x9280_02a0, // movn x0, #21
    0xd65f_03c0, // ret
];

pub(super) const UNIX_SOCKET: &[u32] = &[
    0x5280_0020, // mov w0, #1 (AF_UNIX)
    0x5281_0021, // mov w1, #0x801 (SOCK_STREAM | SOCK_NONBLOCK)
    0x72a0_0101, // movk w1, #8, lsl #16 (SOCK_CLOEXEC)
    0x5280_0002, // mov w2, #0
    0xd280_18c8, // mov x8, #198
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const BIND: &[u32] = &direct_syscall(200);

pub(super) const LISTEN: &[u32] = &direct_syscall(201);

pub(super) const ACCEPT: &[u32] = &[
    0xd280_0001, // mov x1, #0
    0xd280_0002, // mov x2, #0
    0x5281_0003, // mov w3, #0x800
    0x72a0_0103, // movk w3, #8, lsl #16
    0xd280_1e48, // mov x8, #242
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const CONNECT: &[u32] = &direct_syscall(203);

pub(super) const NAME: &[u32] = &direct_syscall(204);

pub(super) const RECEIVE: &[u32] = &[
    0xd280_0003, // mov x3, #0
    0xd280_0004, // mov x4, #0
    0xd280_0005, // mov x5, #0
    0xd280_19e8, // mov x8, #207
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const SEND: &[u32] = &[
    0xd288_0003, // mov x3, #0x4000
    0xd280_0004, // mov x4, #0
    0xd280_0005, // mov x5, #0
    0xd280_19c8, // mov x8, #206
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const REUSE: &[u32] = &[
    0xd280_0021, // mov x1, #1
    0xd280_0042, // mov x2, #2
    0xd280_1a08, // mov x8, #208
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const IPV6_ONLY: &[u32] = &[
    0xd100_43ff, // sub sp, sp, #16
    0xd280_0029, // mov x9, #1
    0xb900_03e9, // str w9, [sp]
    0xd280_0521, // mov x1, #41 (IPPROTO_IPV6)
    0xd280_0342, // mov x2, #26 (IPV6_V6ONLY)
    0x9100_03e3, // add x3, sp, #0
    0xd280_0084, // mov x4, #4
    0xd280_1a08, // mov x8, #208 (setsockopt)
    0xd400_0001, // svc #0
    0x9100_43ff, // add sp, sp, #16
    0x2a00_03e0, // mov w0, w0
    0xd65f_03c0, // ret
];

pub(super) const ERROR: &[u32] = &[
    0xd280_0021, // mov x1, #1
    0xd280_0082, // mov x2, #4
    0xd280_1a28, // mov x8, #209
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const SHUTDOWN: &[u32] = &direct_syscall(210);

pub(super) const POLL: &[u32] = &[
    0xf100_043f, // cmp x1, #1
    0x5400_01e1, // b.ne poll_invalid
    0x5280_7d0a, // mov w10, #1000
    0x1aca_0849, // udiv w9, w2, w10
    0x1b0a_892b, // msub w11, w9, w10, w2
    0xd288_480c, // movz x12, #16960
    0xf2a0_01ec, // movk x12, #15, lsl #16
    0x9b0c_7d6b, // mul x11, x11, x12
    0xa9bf_2fe9, // stp x9, x11, [sp, #-16]!
    0x9100_03e2, // mov x2, sp
    0xd280_0003, // mov x3, #0
    0xd280_0004, // mov x4, #0
    0xd280_0928, // mov x8, #73
    0xd400_0001, // svc #0
    0x9100_43ff, // add sp, sp, #16
    0xd65f_03c0, // ret
    // poll_invalid:
    0x9280_02a0, // movn x0, #21
    0xd65f_03c0, // ret
];
