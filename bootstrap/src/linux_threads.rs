// Copyright Bret Taylor

//! Syscall-only ARM64 ELF adapters for scoped threads and mutexes.

// These are internal replacements for the Darwin adapter imports. The only
// required attributes are the compiler-emitted null defaults. The handle
// is a 16-byte-aligned pointer to a private TID word above the child stack.
// The 64 KiB guard works with 4, 16 and 64 KiB Linux page configurations.

pub(super) const THREAD_START: &[u32] = &[
    0xa9be_53f3, // stp x19, x20, [sp, #-32]!
    0xa901_5bf5, // stp x21, x22, [sp, #16]
    0xaa00_03f3, // mov x19, x0 (Retain handle output, worker entry and argument)
    0xaa02_03f4, // mov x20, x2
    0xaa03_03f5, // mov x21, x3
    0xd280_0000, // mov x0, #0
    0xd2a0_0221, // mov x1, #0x110000 (64 KiB guard plus 1 MiB stack)
    0xd280_0002, // mov x2, #0 (PROT_NONE)
    0xd280_0443, // mov x3, #34 (MAP_PRIVATE | MAP_ANONYMOUS)
    0x9280_0004, // mov x4, #-1
    0xd280_0005, // mov x5, #0
    0xd280_1bc8, // mov x8, #222 (mmap)
    0xd400_0001, // svc #0
    0xb13f_fc1f, // cmn x0, #4095
    0x5400_03c2, // b.hs .Lstart_fail
    0xaa00_03f6, // mov x22, x0
    0x9140_42c0, // add x0, x22, #16, lsl #12
    0xd2a0_0201, // mov x1, #0x100000
    0xd280_0062, // mov x2, #3 (PROT_READ | PROT_WRITE)
    0xd280_1c48, // mov x8, #226 (mprotect)
    0xd400_0001, // svc #0
    0xb500_0260, // cbnz x0, .Lstart_unmap
    0x9144_42d6, // add x22, x22, #272, lsl #12
    0xd100_42d6, // sub x22, x22, #16 (The kernel TID word is above the downward-growing stack)
    0xd281_e000, // movz x0, #0xf00
    0xf2a0_06a0, // movk x0, #0x35, lsl #16 (VM | FS | FILES | SIGHAND | THREAD | SYSVSEM | PARENT_SETTID | CHILD_CLEARTID)
    0xaa16_03e1, // mov x1, x22
    0xaa16_03e2, // mov x2, x22 (Parent's TID destination)
    0xd280_0003, // mov x3, #0 (Preserve TPIDR_EL0; omit CLONE_SETTLS)
    0xaa16_03e4, // mov x4, x22 (Child's clear_child_tid address)
    0xd503_3bbf, // dmb ish (Publish argument storage before the worker may start)
    0xd280_1b88, // mov x8, #220 (clone)
    0xd400_0001, // svc #0
    0xb400_01e0, // cbz x0, .Lthread_entry
    0xb7f8_0080, // tbnz x0, #63, .Lclone_failed
    0xf900_0276, // str x22, [x19] (Commit handle after successful creation)
    0xd280_0000, // mov x0, #0
    0x1400_0008, // b .Lstart_done
    0x9100_42d6, // add x22, x22, #16
    0xd144_42d6, // sub x22, x22, #272, lsl #12
    0xaa16_03e0, // mov x0, x22
    0xd2a0_0221, // mov x1, #0x110000
    0xd280_1ae8, // mov x8, #215 (munmap)
    0xd400_0001, // svc #0
    0xd280_0020, // mov x0, #1
    0xa941_5bf5, // ldp x21, x22, [sp, #16]
    0xa8c2_53f3, // ldp x19, x20, [sp], #32
    0xd65f_03c0, // ret
    0xd503_3bbf, // dmb ish
    0xaa15_03e0, // mov x0, x21
    0xd63f_0280, // blr x20
    0xd503_3bbf, // dmb ish (Publish the completed worker writes before the kernel clears its TID)
    0xd280_0000, // mov x0, #0
    0xd280_0ba8, // mov x8, #93 (exit only this thread)
    0xd400_0001, // svc #0
    0xd420_0000, // brk #0
];

pub(super) const THREAD_JOIN: &[u32] = &[
    0xaa00_03e9, // mov x9, x0
    0x88df_fd22, // ldar w2, [x9]
    0x3400_01a2, // cbz w2, .Ljoin_done
    0xaa09_03e0, // mov x0, x9
    0xd280_0001, // mov x1, #0 (FUTEX_WAIT, paired with the kernel's non-private wake)
    0xd280_0003, // mov x3, #0 (No timeout)
    0xd280_0c48, // mov x8, #98 (futex)
    0xd400_0001, // svc #0
    0xb4ff_ff20, // cbz x0, .Ljoin_wait
    0xb100_101f, // cmn x0, #4 (EINTR)
    0x54ff_fee0, // b.eq .Ljoin_wait
    0xb100_2c1f, // cmn x0, #11 (EAGAIN when the TID changed before sleeping)
    0x54ff_fea0, // b.eq .Ljoin_wait
    0xd280_0020, // mov x0, #1
    0xd65f_03c0, // ret
    0x9100_4120, // add x0, x9, #16
    0xd144_4000, // sub x0, x0, #272, lsl #12
    0xd2a0_0221, // mov x1, #0x110000
    0xd280_1ae8, // mov x8, #215 (munmap)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const MUTEX_LOCK: &[u32] = &[
    0xaa00_03e9, // mov x9, x0
    0x5280_002a, // mov w10, #1
    0x885f_fd2b, // ldaxr w11, [x9]
    0x3500_008b, // cbnz w11, .Llock_contended
    0x880c_7d2a, // stxr w12, w10, [x9]
    0x35ff_ffac, // cbnz w12, .Llock_fast
    0xd65f_03c0, // ret
    0x5280_004a, // mov w10, #2 (Record that unlock must wake a possible waiter)
    0x885f_fd2b, // ldaxr w11, [x9]
    0x880c_7d2a, // stxr w12, w10, [x9]
    0x35ff_ffcc, // cbnz w12, .Llock_retry
    0x3400_01ab, // cbz w11, .Llock_done
    0xaa09_03e0, // mov x0, x9
    0xd280_1001, // mov x1, #128 (FUTEX_WAIT_PRIVATE)
    0xd280_0042, // mov x2, #2
    0xd280_0003, // mov x3, #0
    0xd280_0c48, // mov x8, #98 (futex)
    0xd400_0001, // svc #0
    0xb4ff_fec0, // cbz x0, .Llock_retry
    0xb100_101f, // cmn x0, #4 (EINTR)
    0x54ff_fe80, // b.eq .Llock_retry
    0xb100_2c1f, // cmn x0, #11 (EAGAIN)
    0x54ff_fe40, // b.eq .Llock_retry
    0xd420_0000, // brk #0
    0xd65f_03c0, // ret
];

pub(super) const MUTEX_UNLOCK: &[u32] = &[
    0x885f_7c09, // ldxr w9, [x0]
    0x880a_fc1f, // stlxr w10, wzr, [x0]
    0x35ff_ffca, // cbnz w10, .Lunlock_retry
    0x7100_093f, // cmp w9, #2
    0x5400_00c1, // b.ne .Lunlock_done
    0xd280_1021, // mov x1, #129 (FUTEX_WAKE_PRIVATE)
    0xd280_0022, // mov x2, #1
    0xd280_0c48, // mov x8, #98 (futex)
    0xd400_0001, // svc #0
    0xb7f8_0040, // tbnz x0, #63, .Lunlock_fault
    0xd65f_03c0, // ret
    0xd420_0000, // brk #0
];

pub(super) const MUTEX_TRY_LOCK: &[u32] = &[
    0x5280_0029, // mov w9, #1
    0x885f_fc0a, // ldaxr w10, [x0]
    0x3500_00aa, // cbnz w10, .Ltry_busy
    0x880b_7c09, // stxr w11, w9, [x0]
    0x35ff_ffab, // cbnz w11, .Ltry_retry
    0x5280_0020, // mov w0, #1
    0xd65f_03c0, // ret
    0xd503_3f5f, // clrex
    0x5280_0000, // mov w0, #0
    0xd65f_03c0, // ret
];
