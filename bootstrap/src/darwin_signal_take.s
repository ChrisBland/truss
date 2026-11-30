    movz w9, #16386
    and w0, w0, w9
    cbz w0, 1f
    sub sp, sp, #16
    str x0, [sp]
    str wzr, [sp, #8]
    add x0, sp, #0
    add x1, sp, #8
    bl _sigwait
    ldr w9, [sp, #8]
    sub w0, wzr, w0
    cmp w0, #0
    csel w0, w9, w0, eq
    add sp, sp, #16
1:
