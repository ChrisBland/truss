// Copyright Bret Taylor

//! Static Linux equivalents of the private ARM64 pthread_sigmask and sigwait projections.

pub(super) const MASK: &[u32] = &[
    0x5100_0400, // sub w0, w0, #1 (Darwin block/unblock 1/2 to Linux 0/1)
    0xd280_0103, // mov x3, #8 (kernel sigset size)
    0xd280_10e8, // mov x8, #135 (rt_sigprocmask)
    0xd400_0001, // svc #0
    0x4b00_03e0, // neg w0, w0 (return positive errno like pthread_sigmask)
    0xd65f_03c0, // ret
];

pub(super) const TAKE: &[u32] = &[
    0xaa01_03e9, // mov x9, x1 (private output for the selected signal)
    0xa9bf_7fff, // stp xzr, xzr, [sp, #-16]! (zero timeout)
    0xd280_0001, // mov x1, #0 (no siginfo)
    0x9100_03e2, // mov x2, sp
    0xd280_0103, // mov x3, #8
    0xd280_1128, // mov x8, #137 (rt_sigtimedwait)
    0xd400_0001, // svc #0
    0x9100_43ff, // add sp, sp, #16
    0xf100_001f, // cmp x0, #0
    0x5400_008b, // b.lt failure
    0xb900_0120, // str w0, [x9]
    0x5280_0000, // mov w0, #0 (sigwait success status)
    0xd65f_03c0, // ret
    0x4b00_03e0, // neg w0, w0 (return positive errno like sigwait)
    0xd65f_03c0, // ret
];
