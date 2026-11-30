// Copyright Bret Taylor

//! Linux ARM64 descriptor-relative adapters for checked rooted paths.

// The caller checked the terminal NUL and placed the mode in its fixed
// variadic stack slot. Accept only the rooted provider's three flag shapes.
pub(super) const OPEN: &[u32] = &[
    0xb940_03e3, // ldr w3, [sp] (mode)
    0x5298_0009, // movz w9, #0xc000 (O_DIRECTORY | O_NOFOLLOW)
    0x72a0_0109, // movk w9, #8, lsl #16 (O_CLOEXEC)
    0x6b09_005f, // cmp w2, w9
    0x5400_01a0, // b.eq open_directory
    0x7100_001f, // cmp w0, #0
    0x5400_026b, // b.lt open_invalid (a file open must use a directory descriptor)
    0x5291_2009, // movz w9, #0x8900 (O_NOFOLLOW | O_NONBLOCK | O_NOCTTY)
    0x72a0_0109, // movk w9, #8, lsl #16 (O_CLOEXEC)
    0x6b09_005f, // cmp w2, w9
    0x5400_0160, // b.eq open_plain
    0x1103_0929, // add w9, w9, #0xc2 (O_CREAT | O_EXCL | O_RDWR)
    0x6b09_005f, // cmp w2, w9
    0x5400_0181, // b.ne open_invalid
    0x7106_007f, // cmp w3, #384 (0600)
    0x5400_0141, // b.ne open_invalid
    0x1400_0006, // b open_call
    0x7100_001f, // open_directory: cmp w0, #0
    0x5400_006a, // b.ge open_plain
    0x3101_901f, // cmn w0, #100 (AT_FDCWD is valid only for directory opening)
    0x5400_00a1, // b.ne open_invalid
    0x3500_0083, // open_plain: cbnz w3, open_invalid
    0xd280_0708, // open_call: mov x8, #56 (openat)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
    0x9280_02a0, // open_invalid: mov x0, #-22
    0xd65f_03c0, // ret
];

pub(super) const RENAME: &[u32] = &[
    0x7100_001f, // cmp w0, #0
    0x5400_00cb, // b.lt rename_invalid
    0x2a00_03e2, // mov w2, w0 (the same descriptor for both names)
    0xd280_0004, // mov x4, #0 (ordinary replacement)
    0xd280_2288, // mov x8, #276 (renameat2)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
    0x9280_02a0, // rename_invalid: mov x0, #-22
    0xd65f_03c0, // ret
];

pub(super) const UNLINK: &[u32] = &[
    0x7100_001f, // cmp w0, #0
    0x5400_00ab, // b.lt unlink_invalid
    0x5280_0002, // mov w2, #0 (no AT_REMOVEDIR)
    0xd280_0468, // mov x8, #35 (unlinkat)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
    0x9280_02a0, // unlink_invalid: mov x0, #-22
    0xd65f_03c0, // ret
];
