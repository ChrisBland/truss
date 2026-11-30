// Copyright Bret Taylor

//! Bounded Linux getrandom behind the checked getentropy ABI.

pub(super) const WORDS: &[u32] = &[
    // entropy:
    0xf104_003f, // cmp x1, #256
    0x5400_0188, // b.hi invalid
    0xb400_0121, // cbz x1, success
    0xf81f_0fe1, // str x1, [sp, #-16]!
    0xd280_0002, // mov x2, #0
    0xd280_22c8, // mov x8, #278
    0xd400_0001, // svc #0
    0xf841_07e9, // ldr x9, [sp], #16
    0xeb09_001f, // cmp x0, x9
    0x5a9f_03e0, // csetm w0, ne
    0xd65f_03c0, // ret
    // success:
    0x5280_0000, // mov w0, #0
    0xd65f_03c0, // ret
    // invalid:
    0x1280_0000, // movn w0, #0
    0xd65f_03c0, // ret
];
