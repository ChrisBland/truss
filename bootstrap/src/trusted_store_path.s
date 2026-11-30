    cmp x2, #1024
    b.lo 1f
    sub sp, sp, #16
    str x1, [sp]
    mov w1, #102
    bl _fcntl
    add sp, sp, #16
    cbz xzr, 2f
1:
    movz w0, #65535
    movk w0, #65535, lsl #16
2:
