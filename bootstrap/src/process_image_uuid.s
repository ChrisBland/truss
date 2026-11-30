    cmp x1, #16
    b.lo 4f
    str x0, [sp, #-16]!
    movz w0, #0
    bl __dyld_get_image_header
    ldr x6, [sp], #16
    cbz x0, 4f
    ldr w7, [x0]
    movz w8, #64207
    movk w8, #65261, lsl #16
    cmp w7, w8
    b.ne 4f
    ldr w7, [x0, #12]
    cmp w7, #2
    b.ne 4f
    ldr w1, [x0, #16]
    ldr w2, [x0, #20]
    add x0, x0, #32
1:
    cbz w1, 4f
    cmp w2, #8
    b.lo 4f
    ldr w3, [x0]
    ldr w4, [x0, #4]
    cmp w4, #8
    b.lo 4f
    cmp w4, w2
    b.hi 4f
    and x8, x4, #7
    cbnz x8, 4f
    cmp w3, #27
    b.eq 2f
    add x0, x0, x4
    sub w2, w2, w4
    sub w1, w1, #1
    cbz xzr, 1b
2:
    cmp w4, #24
    b.ne 4f
    ldr x3, [x0, #8]
    ldr x4, [x0, #16]
    orr x8, x3, x4
    cbz x8, 4f
    str x3, [x6]
    str x4, [x6, #8]
    movz w0, #1
    cbz xzr, 5f
4:
    movz w0, #0
5:
