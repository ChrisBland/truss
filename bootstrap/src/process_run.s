    sub sp, sp, #32
    str x19, [sp]
    str x20, [sp, #8]
    str x0, [sp, #16]
    mov x19, sp
    mov x10, #1
    mov x11, #0
    cbz x2, 3f
1:
    adds x10, x10, #1
    b.cs 6f
2:
    cmp x11, x2
    b.hs 6f
    ldrb w13, [x1, x11]
    add x11, x11, #1
    cbnz w13, 2b
    cmp x11, x2
    b.lo 1b
3:
    adds x12, x10, #4
    b.cs 6f
    lsr x13, x12, #61
    cbnz x13, 6f
    mov x13, #8
    mul x20, x12, x13
    lsr x20, x20, #4
    mov x13, #16
    mul x20, x20, x13
    mov x12, x20
    mov x13, #4096
9:
    cmp x12, x13
    b.lo 10f
    sub sp, sp, #1, lsl #12
    str xzr, [sp]
    sub x12, x12, x13
    cbz xzr, 9b
10:
    sub sp, sp, x12
    str xzr, [sp]
    add x9, sp, #16
    str x0, [x9]
    mov x10, #1
    mov x11, #0
    cbz x2, 13f
11:
    add x12, x1, x11
    str x12, [x9, x10, lsl #3]
    add x10, x10, #1
12:
    ldrb w13, [x1, x11]
    add x11, x11, #1
    cbnz w13, 12b
    cmp x11, x2
    b.lo 11b
13:
    str xzr, [x9, x10, lsl #3]
    bl __NSGetEnviron
    ldr x5, [x0]
    mov x0, sp
    ldr x1, [x19, #16]
    mov x2, #0
    mov x3, #0
    add x4, sp, #16
    bl _posix_spawn
    cbnz w0, 6f
4:
    ldr w0, [sp]
    add x1, sp, #4
    mov x2, #0
    bl _waitpid
    cmp w0, #0
    b.ge 5f
    bl ___error
    ldr w0, [x0]
    cmp w0, #4
    b.eq 4b
6:
    mov w0, #256
    cbz xzr, 8f
5:
    ldr w0, [sp, #4]
    lsr w9, w0, #7
    sub w9, w0, w9, lsl #7
    cmp w9, #127
    b.eq 4b
    cbnz w9, 7f
    lsr w0, w0, #8
    lsr w9, w0, #8
    sub w0, w0, w9, lsl #8
    cbz xzr, 8f
7:
    add w0, w9, #128
8:
    mov sp, x19
    ldr x19, [sp]
    ldr x20, [sp, #8]
    add sp, sp, #32
