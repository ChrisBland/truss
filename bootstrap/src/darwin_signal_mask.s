    sub sp, sp, #16
    movz w9, #16386
    and w0, w0, w9
    str x0, [sp]
    str xzr, [sp, #8]
    cmp w1, #0
    movz w9, #1
    movz w10, #2
    csel w0, w9, w10, ne
    add x1, sp, #0
    add x2, sp, #8
    bl _pthread_sigmask
    ldr w9, [sp, #8]
    movz w10, #16386
    and w9, w9, w10
    sub w0, wzr, w0
    cmp w0, #0
    csel w0, w9, w0, eq
    add sp, sp, #16
