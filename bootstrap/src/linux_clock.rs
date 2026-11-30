// Copyright Bret Taylor

//! Static ARM64 Linux clock_gettime bindings with fixed, private timespecs.

pub(super) const MONOTONIC: &[u32] = &[
    0xd100_43ff, // sub sp, sp, #16
    0x7100_181f, // cmp w0, #6 (checked monotonic selector)
    0x5400_0221, // b.ne failed
    0x5280_0020, // mov w0, #1 (CLOCK_MONOTONIC)
    0x9100_03e1, // mov x1, sp
    0xd280_0e28, // mov x8, #113 (clock_gettime)
    0xd400_0001, // svc #0
    0xb500_0180, // cbnz x0, failed
    0xa940_2be9, // ldp x9, x10, [sp] (signed seconds and nanoseconds)
    0xb7f8_0149, // tbnz x9, #63, failed
    0xd299_400b, // movz x11, #51712
    0xf2a7_734b, // movk x11, #15258, lsl #16 (1,000,000,000)
    0xeb0b_015f, // cmp x10, x11
    0x5400_00c2, // b.hs failed (also catches negative nanoseconds)
    0x9bcb_7d2c, // umulh x12, x9, x11
    0xb500_008c, // cbnz x12, failed (product overflow)
    0x9b0b_7d2c, // mul x12, x9, x11
    0xab0a_0180, // adds x0, x12, x10
    0x5400_0043, // b.cc done (no carry on the addition)
    0xaa1f_03e0, // failed: mov x0, xzr
    0x9100_43ff, // done: add sp, sp, #16
    0xd65f_03c0, // ret
];

pub(super) const REALTIME: &[u32] = &[
    0xd100_43ff, // sub sp, sp, #16
    0x5280_0000, // mov w0, #0 (CLOCK_REALTIME)
    0x9100_03e1, // mov x1, sp
    0xd280_0e28, // mov x8, #113 (clock_gettime)
    0xd400_0001, // svc #0
    0xb500_0060, // cbnz x0, failed
    0xf940_03e0, // ldr x0, [sp] (only the signed seconds)
    0x1400_0002, // b done
    0x9280_0000, // failed: movn x0, #0
    0x9100_43ff, // done: add sp, sp, #16
    0xd65f_03c0, // ret
];
