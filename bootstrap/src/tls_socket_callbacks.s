    // Install two exact code pointers on a private Secure Transport context.
    sub sp, sp, #16
    str x0, [sp]
    str x1, [sp, #8]
    adr x1, 2f
    adr x2, 3f
    bl _SSLSetIOFuncs
    cbnz w0, 1f
    ldr x0, [sp]
    ldr x1, [sp, #8]
    bl _SSLSetConnection
1:
    add sp, sp, #16
    cbz xzr, 12f

2:  // SSLReadFunc
    movz x3, #0
    movz x4, #1
    cbz xzr, 4f
3:  // SSLWriteFunc
    movz x3, #8, lsl #16  // Darwin MSG_NOSIGNAL
    movz x4, #4

4:  // Callback entry. x2 points to the requested byte count and result.
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    sub sp, sp, #32
    str x0, [sp]
    str x2, [sp, #8]
    str x4, [sp, #16]
    ldr x2, [x2]
    str x2, [sp, #24]
    cbz x2, 10f
    ldr w0, [x0]
    cmp x4, #1
    b.ne 5f
    bl _recv
    cbz xzr, 6f
5:
    bl _send
6:
    cmp x0, #0
    b.lt 7f
    cbz x0, 9f
    ldr x9, [sp, #24]
    cmp x0, x9
    b.hi 9f
    ldr x10, [sp, #8]
    str x0, [x10]
    b.eq 10f
    cbz xzr, 8f
7:
    bl ___error
    ldr w9, [x0]
    cmp w9, #4  // EINTR
    b.eq 11f
    cmp w9, #35 // EAGAIN
    b.eq 11f
9:
    ldr x10, [sp, #8]
    str xzr, [x10]
    movz x0, #55730 // errSSLClosedAbort
    movk x0, #65535, lsl #16
    ldr x9, [sp]
    str wzr, [x9, #4]
    add sp, sp, #32
    ldp x29, x30, [sp], #16
    ret
10:
    movz x0, #0
    ldr x9, [sp]
    str wzr, [x9, #4]
    add sp, sp, #32
    ldp x29, x30, [sp], #16
    ret
11:
    ldr x10, [sp, #8]
    str xzr, [x10]
    // A short nonnegative transfer already stored its nonzero count above.
8:
    movz x0, #55733 // errSSLWouldBlock
    movk x0, #65535, lsl #16
    ldr x9, [sp]
    ldr w10, [sp, #16]
    str w10, [x9, #4]
    add sp, sp, #32
    ldp x29, x30, [sp], #16
    ret
12:
