    movz x9, #65527
    cmp x2, x9
    b.hi 1f
    cmp x4, #16
    b.eq 2f
    cmp x4, #28
    b.ne 1f
2:
    sub sp, sp, #96
    str x2, [sp, #64]
    str x4, [sp, #72]
    str xzr, [sp, #80]
    cbnz x2, 6f
    add x1, sp, #80
    movz x2, #1
6:
    str x1, [sp]
    str x2, [sp, #8]
    str x3, [sp, #16]
    str x4, [sp, #24]
    add x9, sp, #0
    str x9, [sp, #32]
    movz x9, #1
    str x9, [sp, #40]
    str xzr, [sp, #48]
    str xzr, [sp, #56]
    add x1, sp, #16
    movz w2, #0
    bl _recvmsg
    cmp x0, #0
    b.lt 3f
    ldr w9, [sp, #24]
    ldr x10, [sp, #72]
    cmp x9, x10
    b.ne 4f
    ldr x10, [sp, #64]
    cbnz x10, 7f
    cmp x0, #1
    b.hi 4f
    cbz x0, 8f
    movz x0, #1, lsl #16
    cbz xzr, 3f
7:
    cmp x0, x10
    b.hi 4f
8:
    ldr w9, [sp, #60]
    lsr x9, x9, #4
    and x9, x9, #1
    movz x10, #1, lsl #16
    cmp w9, #0
    csel x10, xzr, x10, eq
    add x0, x0, x10
3:
    add sp, sp, #96
    cbz xzr, 5f
4:
    add sp, sp, #96
1:
    movz x0, #0
    sub x0, x0, #2
5:
