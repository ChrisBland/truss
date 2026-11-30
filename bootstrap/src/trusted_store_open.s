    cbz x2, 1f
    sub x9, x2, #1
    ldrb w9, [x1, x9]
    cbnz w9, 1f
    mov w2, w3
    sub sp, sp, #16
    str w4, [sp]
    bl _openat
    add sp, sp, #16
    cbz xzr, 2f
1:
    movz w0, #65535
    movk w0, #65535, lsl #16
2:
