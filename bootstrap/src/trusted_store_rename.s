    cbz x2, 1f
    cbz x4, 1f
    sub x9, x2, #1
    ldrb w9, [x1, x9]
    cbnz w9, 1f
    sub x9, x4, #1
    ldrb w9, [x3, x9]
    cbnz w9, 1f
    mov w2, w0
    bl _renameat
    cbz xzr, 2f
1:
    movz w0, #65535
    movk w0, #65535, lsl #16
2:
