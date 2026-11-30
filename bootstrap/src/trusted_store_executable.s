    cmp x1, #1024
    b.lo 1f
    sub sp, sp, #16
    movz w9, #1024
    str w9, [sp]
    add x1, sp, #0
    bl __NSGetExecutablePath
    add sp, sp, #16
    cbz xzr, 2f
1:
    movz w0, #65535
    movk w0, #65535, lsl #16
2:
