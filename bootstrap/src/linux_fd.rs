// Copyright Bret Taylor

//! Linux ARM64 adapters for checked descriptor operations.

// Direct calls retain the typed caller's fd, span, extent, and optional offset.
pub(super) const WRITE: &[u32] = &direct_syscall(64);
pub(super) const CLOSE: &[u32] = &direct_syscall(57);
pub(super) const READ: &[u32] = &direct_syscall(63);
pub(super) const READ_AT: &[u32] = &direct_syscall(67); // pread64, offset in x3
pub(super) const STABLE_READ_AT: &[u32] = &[
    0xd280_0868, // mov x8, #67 (pread64)
    0xd400_0001, // svc #0
    0xf100_001f, // cmp x0, #0
    0xda9f_a000, // csinv x0, x0, xzr, ge (normalize any negative result to -1)
    0xd65f_03c0, // ret
];
pub(super) const WRITE_AT: &[u32] = &direct_syscall(68); // pwrite64, offset in x3
pub(super) const SYNC: &[u32] = &direct_syscall(82); // fsync
pub(super) const RESIZE: &[u32] = &direct_syscall(46); // ftruncate, length in x1

pub(super) const fn direct_syscall(number: u32) -> [u32; 3] {
    [
        0xd280_0008 | (number << 5), // mov x8, #number
        0xd400_0001,                 // svc #0
        0xd65f_03c0,                 // ret
    ]
}

// The caller already supplied private 144-byte stat scratch. Linux writes a
// 128-byte record there. Project only the two fields the checked caller reads.
pub(super) const STAT: &[u32] = &[
    0xf81f_0fe1, // str x1, [sp, #-16]!
    0xd280_0a08, // mov x8, #80 (fstat)
    0xd400_0001, // svc #0
    0xf841_07e1, // ldr x1, [sp], #16
    0xb500_00a0, // cbnz x0, done
    0xb940_1029, // ldr w9, [x1, #16] (Linux st_mode)
    0xf940_182a, // ldr x10, [x1, #48] (Linux st_size)
    0x7900_0829, // strh w9, [x1, #4]
    0xf900_302a, // str x10, [x1, #96]
    0xd65f_03c0, // done: ret
];

pub(super) const GETDENTS: &[u32] = &[
    0xd35f_fc49, // lsr x9, x2, #31 (bound the 32-bit count and signed result)
    0xb500_0089, // cbnz x9, invalid
    0xd280_07a8, // mov x8, #61 (getdents64)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
    0x9280_02a0, // invalid: movn x0, #21 (-EINVAL)
    0xd65f_03c0, // ret
];
