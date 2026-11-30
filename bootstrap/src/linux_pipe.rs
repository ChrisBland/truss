// Copyright Bret Taylor

//! Linux bindings for one private nonblocking pipe and one counted write.

pub(super) const OPEN: &[u32] = &[
    0x5281_0001, // mov w1, #2048 (O_NONBLOCK)
    0x72a0_0101, // movk w1, #8, lsl #16 (O_CLOEXEC)
    0xd280_0768, // mov x8, #59 (pipe2)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
];

pub(super) const WRITE: &[u32] = &[
    0xd101_03ff, // sub sp, sp, #64
    0xa902_07e0, // stp x0, x1, [sp, #32] (descriptor and slice address)
    0xf900_1be2, // str x2, [sp, #48] (slice extent)
    0xd282_0009, // mov x9, #4096 (SIGPIPE bit)
    0xf900_03e9, // str x9, [sp]
    0xd280_0000, // mov x0, #0 (SIG_BLOCK)
    0x9100_03e1, // mov x1, sp
    0x9100_23e2, // add x2, sp, #8 (old mask)
    0xd280_0103, // mov x3, #8 (kernel sigset size)
    0xd280_10e8, // mov x8, #135 (rt_sigprocmask)
    0xd400_0001, // svc #0
    0xb500_03c0, // cbnz x0, done (block failed)
    0x9100_43e0, // add x0, sp, #16 (pending mask)
    0xd280_0101, // mov x1, #8
    0xd280_1108, // mov x8, #136 (rt_sigpending)
    0xd400_0001, // svc #0
    0xb500_0200, // cbnz x0, save_error (skip write if inspection failed)
    0xa942_07e0, // ldp x0, x1, [sp, #32]
    0xf940_1be2, // ldr x2, [sp, #48]
    0xd280_0808, // mov x8, #64 (write)
    0xd400_0001, // svc #0
    0xf900_1be0, // str x0, [sp, #48] (raw result)
    0xf940_0be9, // ldr x9, [sp, #16]
    0x3760_0149, // tbnz w9, #12, restore (preserve preexisting pending SIGPIPE)
    0xa901_7fff, // stp xzr, xzr, [sp, #16] (zero timeout, including after a partial write)
    0x9100_03e0, // mov x0, sp
    0xd280_0001, // mov x1, #0 (omit siginfo)
    0x9100_43e2, // add x2, sp, #16
    0xd280_0103, // mov x3, #8
    0xd280_1128, // mov x8, #137 (rt_sigtimedwait)
    0xd400_0001, // svc #0 (consume a new SIGPIPE if one is present)
    0x1400_0002, // b restore
    0xf900_1be0, // save_error: str x0, [sp, #48]
    0xd280_0040, // restore: mov x0, #2 (SIG_SETMASK)
    0x9100_23e1, // add x1, sp, #8
    0xd280_0002, // mov x2, #0
    0xd280_0103, // mov x3, #8
    0xd280_10e8, // mov x8, #135 (rt_sigprocmask)
    0xd400_0001, // svc #0
    0xb500_0040, // cbnz x0, done (return raw restoration error)
    0xf940_1be0, // ldr x0, [sp, #48]
    0x9101_03ff, // done: add sp, sp, #64
    0xd65f_03c0, // ret
];
