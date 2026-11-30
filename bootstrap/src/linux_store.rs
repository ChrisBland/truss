// Copyright Bret Taylor

//! Checked ARM64 Linux workspace descriptor paths.

// The existing store adapter bounds the mutable output at 1024 bytes,
// sets the private command to 102, and passes its pointer on the stack.
// Accept that command only. Build a bounded procfs path for the positive
// descriptor and accept an absolute, untruncated target with space for NUL.
pub(super) const DESCRIPTOR_PATH: &[u32] = &[
    // descriptor_path:
    0x7101_983f, // cmp w1, #102
    0x5400_0721, // b.ne invalid
    0x37f8_0700, // tbnz w0, #31, invalid
    0xf940_03e2, // ldr x2, [sp]
    0xd100_c3ff, // sub sp, sp, #48
    0xf900_13e2, // str x2, [sp, #32]
    0x9100_7fea, // add x10, sp, #31
    0x3900_015f, // strb wzr, [x10]
    0x5280_014b, // mov w11, #10
    // decimal:
    0x1acb_080c, // udiv w12, w0, w11
    0x1b0b_818d, // msub w13, w12, w11, w0
    0x1100_c1ad, // add w13, w13, #48
    0x381f_fd4d, // strb w13, [x10, #-1]!
    0x2a0c_03e0, // mov w0, w12
    0x35ff_ff60, // cbnz w0, decimal
    0xd100_3941, // sub x1, x10, #14
    0xd28e_05ec, // movz x12, #0x702f
    0xf2ad_ee4c, // movk x12, #0x6f72, lsl #16
    0xf2c5_ec6c, // movk x12, #0x2f63, lsl #32
    0xf2ec_ae6c, // movk x12, #0x6573, lsl #48
    0xf900_002c, // str x12, [x1]
    0x528c_cd8d, // movz w13, #0x666c
    0x72ac_c5ed, // movk w13, #0x662f, lsl #16
    0xb900_082d, // str w13, [x1, #8]
    0x5285_ec8d, // mov w13, #0x2f64
    0x7900_182d, // strh w13, [x1, #12]
    0x9280_0c60, // movn x0, #99
    0xd280_8003, // mov x3, #1024
    0xd280_09c8, // mov x8, #78
    0xd400_0001, // svc #0
    0xf100_041f, // cmp x0, #1
    0x5400_034b, // b.lt restore_invalid
    0xf110_001f, // cmp x0, #1024
    0x5400_0302, // b.hs restore_invalid
    0xf940_13e2, // ldr x2, [sp, #32]
    0x3940_0049, // ldrb w9, [x2]
    0x7100_bd3f, // cmp w9, #47
    0x5400_0281, // b.ne restore_invalid
    0xf100_281f, // cmp x0, #10
    0x5400_01c3, // b.lo success
    0xd100_280a, // sub x10, x0, #10
    0x8b0a_004a, // add x10, x2, x10
    0xf940_014b, // ldr x11, [x10]
    0xd285_040c, // movz x12, #0x2820
    0xf2ac_ac8c, // movk x12, #0x6564, lsl #16
    0xf2cc_ad8c, // movk x12, #0x656c, lsl #32
    0xf2ec_ae8c, // movk x12, #0x6574, lsl #48
    0xeb0c_017f, // cmp x11, x12
    0x5400_00a1, // b.ne success
    0x7940_114b, // ldrh w11, [x10, #8]
    0x5285_2c8c, // mov w12, #0x2964
    0x6b0c_017f, // cmp w11, w12
    0x5400_00a0, // b.eq restore_invalid
    // success:
    0x3820_685f, // strb wzr, [x2, x0]
    0x5280_0000, // mov w0, #0
    0x9100_c3ff, // add sp, sp, #48
    0xd65f_03c0, // ret
    // restore_invalid:
    0x9100_c3ff, // add sp, sp, #48
    // invalid:
    0x1280_0000, // movn w0, #0
    0xd65f_03c0, // ret
];
