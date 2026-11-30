// Copyright Bret Taylor

//! Static ARM64 Linux datagram adapters for the checked descriptor and spans.

pub(super) const SOCKET: &[u32] = &[
    0x7100_081f, // cmp w0, #2
    0x5400_0060, // b.eq open
    0x7100_281f, // cmp w0, #10
    0x5400_00e1, // b.ne invalid
    0x5281_0041, // open: movz w1, #2050 (SOCK_DGRAM | SOCK_NONBLOCK)
    0x72a0_0101, // movk w1, #8, lsl #16 (SOCK_CLOEXEC)
    0x2a1f_03e2, // mov w2, wzr
    0xd280_18c8, // mov x8, #198 (socket)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
    0x9280_02a0, // invalid: movn x0, #21 (-EINVAL)
    0xd65f_03c0, // ret
];

pub(super) const SEND: &[u32] = &[
    0xd29f_fee9, // movz x9, #65527
    0xeb09_005f, // cmp x2, x9 (payload extent)
    0x5400_0168, // b.hi invalid
    0xf100_409f, // cmp x4, #16 (IPv4 sockaddr extent)
    0x5400_0060, // b.eq send
    0xf100_709f, // cmp x4, #28 (IPv6 sockaddr extent)
    0x5400_00e1, // b.ne invalid
    0xaa04_03e5, // send: mov x5, x4
    0xaa03_03e4, // mov x4, x3
    0x5288_0003, // movz w3, #16384 (MSG_NOSIGNAL)
    0xd280_19c8, // mov x8, #206 (sendto)
    0xd400_0001, // svc #0
    0xd65f_03c0, // ret
    0x9280_02a0, // invalid: movn x0, #21 (-EINVAL)
    0xd65f_03c0, // ret
];

pub(super) const RECEIVE: &[u32] = &[
    0xd29f_fee9, // movz x9, #65527
    0xeb09_005f, // cmp x2, x9 (payload extent)
    0x5400_0448, // b.hi invalid
    0xf100_409f, // cmp x4, #16
    0x5400_0060, // b.eq receive
    0xf100_709f, // cmp x4, #28
    0x5400_03c1, // b.ne invalid
    0xd101_43ff, // receive: sub sp, sp, #80
    0xf900_03e3, // str x3, [sp] (msg_name)
    0xf900_07e4, // str x4, [sp, #8] (msg_namelen and zero padding)
    0x9100_e3e9, // add x9, sp, #56
    0xf900_0be9, // str x9, [sp, #16] (msg_iov)
    0xd280_0029, // mov x9, #1
    0xf900_0fe9, // str x9, [sp, #24] (msg_iovlen)
    0xa902_7fff, // stp xzr, xzr, [sp, #32] (no ancillary buffer)
    0xf900_1bff, // str xzr, [sp, #48] (msg_flags and padding)
    0xa903_8be1, // stp x1, x2, [sp, #56] (one iovec)
    0x9100_03e1, // mov x1, sp
    0xaa1f_03e2, // mov x2, xzr (return the count copied, plus MSG_TRUNC in msg_flags)
    0xd280_1a88, // mov x8, #212 (recvmsg)
    0xd400_0001, // svc #0
    0xf100_001f, // cmp x0, #0
    0x5400_018b, // b.lt finish (return raw host error)
    0xf940_23e9, // ldr x9, [sp, #64] (submitted iovec size)
    0xeb09_001f, // cmp x0, x9
    0x5400_0108, // b.hi invalid_layout
    0xb940_0be9, // ldr w9, [sp, #8] (actual msg_namelen)
    0x6b04_013f, // cmp w9, w4
    0x5400_00a1, // b.ne invalid_layout
    0xb940_33e9, // ldr w9, [sp, #48]
    0x3628_0089, // tbz w9, #5, finish (MSG_TRUNC)
    0x9140_4000, // add x0, x0, #16, lsl #12 (set bit 16 above count)
    0x1400_0002, // b finish
    0x9280_02a0, // invalid_layout: movn x0, #21
    0x9101_43ff, // finish: add sp, sp, #80
    0xd65f_03c0, // ret
    0x9280_02a0, // invalid: movn x0, #21
    0xd65f_03c0, // ret
];
