    // The layout is context, private socket state, byte pointer, byte length.
    str wzr, [x1, #4]
    sub sp, sp, #16
    str x1, [sp]
    str xzr, [sp, #8]
    mov x1, x2
    movz x9, #16384
    cmp x3, x9
    csel x2, x3, x9, ls
    add x3, sp, #8
