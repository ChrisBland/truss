// Copyright Bret Taylor

//! Linux ARM64 adapters for checked file publication paths.

// The checked caller passes a bounded C path, the admitted flag shape in w1,
// and a mode word in its variadic stack slot. Translate the supported flag
// combinations without passing Darwin flag values to Linux. The proof
// updater's exclusive directory shape uses a Linux flock after openat.
pub(super) const OPEN: &[u32] = &[
    // open:
    0xb940_03e3, // ldr w3, [sp]
    0x5280_000b, // mov w11, #0
    0x5280_2089, // movz w9, #260
    0x72a0_2009, // movk w9, #256, lsl #16
    0x6b09_003f, // cmp w1, w9
    0x5400_02a0, // b.eq read
    0x1100_092a, // add w10, w9, #2
    0x6b0a_003f, // cmp w1, w10
    0x5400_0200, // b.eq update
    0x1128_014a, // add w10, w10, #2560
    0x6b0a_003f, // cmp w1, w10
    0x5400_0240, // b.eq create
    0x52a0_2209, // movz w9, #272, lsl #16
    0x6b09_003f, // cmp w1, w9
    0x5400_02a0, // b.eq directory
    0x1100_812a, // add w10, w9, #32
    0x6b0a_003f, // cmp w1, w10
    0x5400_0220, // b.eq lock_directory
    0x1104_012a, // add w10, w9, #256
    0x6b0a_003f, // cmp w1, w10
    0x5400_0220, // b.eq directory_nofollow
    0x3400_00a1, // cbz w1, read
    0x7100_083f, // cmp w1, #2
    0x5400_05a1, // b.ne follow_read
    // update:
    0x5280_0042, // mov w2, #2
    0x1400_0002, // b ordinary
    // read:
    0x5280_0002, // mov w2, #0
    // ordinary:
    0x5291_2009, // mov w9, #0x8900
    0x1400_000b, // b check_zero
    // create:
    0x7107_fc7f, // cmp w3, #511
    0x5400_0488, // b.hi open_invalid
    0x5280_1842, // mov w2, #0xc2
    0x5291_2009, // mov w9, #0x8900
    0x1400_0007, // b open_flags
    // lock_directory:
    0x5280_002b, // mov w11, #1
    // directory:
    0x5288_0002, // mov w2, #0x4000
    0x1400_0002, // b directory_flags
    // directory_nofollow:
    0x5298_0002, // mov w2, #0xc000
    // directory_flags:
    0x5281_2009, // mov w9, #0x900
    // check_zero:
    0x3500_0363, // cbnz w3, open_invalid
    // open_flags:
    0x72a0_0109, // movk w9, #8, lsl #16
    0x2a09_0042, // orr w2, w2, w9
    0xaa00_03e1, // mov x1, x0
    0x9280_0c60, // movn x0, #99
    0xd280_0708, // mov x8, #56
    0xd400_0001, // svc #0
    0x3400_026b, // cbz w11, open_done
    0xf100_001f, // cmp x0, #0
    0x5400_022b, // b.lt open_done
    0xf81f_0fe0, // str x0, [sp, #-16]!
    // flock_retry:
    0xf940_03e0, // ldr x0, [sp]
    0xd280_0041, // mov x1, #2
    0xd280_0408, // mov x8, #32
    0xd400_0001, // svc #0
    0xb100_101f, // cmn x0, #4
    0x54ff_ff60, // b.eq flock_retry
    0xb400_0100, // cbz x0, flock_done
    0xf900_07e0, // str x0, [sp, #8]
    0xf940_03e0, // ldr x0, [sp]
    0xd280_0728, // mov x8, #57
    0xd400_0001, // svc #0
    0xf940_07e0, // ldr x0, [sp, #8]
    0x9100_43ff, // add sp, sp, #16
    0xd65f_03c0, // ret
    // flock_done:
    0xf841_07e0, // ldr x0, [sp], #16
    // open_done:
    0xd65f_03c0, // ret
    // open_invalid:
    0x9280_02a0, // movn x0, #21
    0xd65f_03c0, // ret
    // follow_read: O_RDONLY | O_NONBLOCK | O_CLOEXEC follows the final link.
    0x5280_0089, // movz w9, #4
    0x72a0_2009, // movk w9, #256, lsl #16
    0x6b09_003f, // cmp w1, w9
    0x54ff_ff61, // b.ne open_invalid
    0x5280_0002, // mov w2, #0
    0x5281_2009, // mov w9, #0x900
    0x17ff_ffdd, // b check_zero
];

pub(super) const RENAME: &[u32] = &[
    0xaa01_03e3, // mov x3, x1 (destination)
    0xaa00_03e1, // mov x1, x0 (source)
    0x9280_0c60, // movn x0, #99 (AT_FDCWD)
    0xaa00_03e2, // mov x2, x0 (AT_FDCWD)
    0xd280_0004, // mov x4, #0 (ordinary replacement)
    0xd280_2288, // mov x8, #276 (renameat2)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const UNLINK: &[u32] = &[
    0xaa00_03e1, // mov x1, x0 (path)
    0x9280_0c60, // movn x0, #99 (AT_FDCWD)
    0x5280_0002, // mov w2, #0 (no AT_REMOVEDIR)
    0xd280_0468, // mov x8, #35 (unlinkat)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const MKDIR: &[u32] = &[
    0x7107_fc3f, // cmp w1, #511
    0x5400_00e8, // b.hi invalid
    0x2a01_03e2, // mov w2, w1 (permissions)
    0xaa00_03e1, // mov x1, x0 (path)
    0x9280_0c60, // movn x0, #99 (AT_FDCWD)
    0xd280_0448, // mov x8, #34 (mkdirat)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
    0x9280_02a0, // invalid: movn x0, #21 (-EINVAL)
    0xd65f_03c0, // ret
];

pub(super) const CHMOD: &[u32] = &[
    0x7107_fc3f, // cmp w1, #511
    0x5400_0088, // b.hi invalid
    0xd280_0688, // mov x8, #52 (fchmod)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
    0x9280_02a0, // invalid: movn x0, #21 (-EINVAL)
    0xd65f_03c0, // ret
];
