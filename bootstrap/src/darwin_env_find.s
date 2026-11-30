    sub sp, sp, #16
    stp x0, x1, [sp]
    bl __NSGetEnviron
    movz x2, #0
    cbz x0, 1f
    ldr x2, [x0]
1:
    ldp x0, x1, [sp]
    add sp, sp, #16
