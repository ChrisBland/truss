// Copyright Bret Taylor

//! Linux ARM64 batch readiness on an exclusive provider-owned pollfd array.

pub(super) const WORDS: &[u32] = &[
    0xf100_203f, // cmp x1, #8 (at least one row)
    0x5400_02a3, // b.lo invalid
    0xf102_003f, // cmp x1, #128 (at most 16 rows)
    0x5400_0268, // b.hi invalid
    0x9240_0829, // and x9, x1, #7
    0xb500_0229, // cbnz x9, invalid (an exact number of rows)
    0x9240_0409, // and x9, x0, #3
    0xb500_01e9, // cbnz x9, invalid (pollfd alignment)
    0x7100_c85f, // cmp w2, #50 (maximum wait in milliseconds)
    0x5400_01a8, // b.hi invalid
    0xd343_fc21, // lsr x1, x1, #3 (nfds = span bytes / 8)
    0x5288_4809, // movz w9, #16960
    0x72a0_01e9, // movk w9, #15, lsl #16 (1 million)
    0x9ba9_7c4a, // umull x10, w2, w9 (nanoseconds)
    0xa9bf_2bff, // stp xzr, x10, [sp, #-16]! (private timespec)
    0x9100_03e2, // mov x2, sp
    0xd280_0003, // mov x3, #0 (keep the signal mask)
    0xd280_0004, // mov x4, #0 (no sigset argument)
    0xd280_0928, // mov x8, #73 (ppoll)
    0xd400_0001, // svc #0
    0x9100_43ff, // add sp, sp, #16
    0xd65f_03c0, // ret
    0x9280_02a0, // invalid: mov x0, #-22
    0xd65f_03c0, // ret
];
