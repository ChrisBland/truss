    cmp x1, #2
    b.lo 9f
    movz x9, #4096
    cmp x1, x9
    b.hi 9f
    ldrb w9, [x0]
    cbz w9, 9f
    sub x9, x1, #1
    ldrb w9, [x0, x9]
    cbnz w9, 9f
    movz x9, #1, lsl #16
    cmp x3, x9
    b.hi 9f
    cmp x5, x9
    b.hi 9f
    sub sp, sp, #2080
    add x12, sp, #32
    str x0, [x12]
    movz x9, #1
    movz x10, #0
    cbz x3, 3f
1:
    cmp x9, #121
    b.hs 8f
    add x11, x2, x10
    str x11, [x12, x9, lsl #3]
    add x9, x9, #1
2:
    ldrb w13, [x2, x10]
    add x10, x10, #1
    cmp x10, x3
    cbz w13, 10f
    b.lo 2b
    cbz xzr, 8f
10:
    b.lo 1b
3:
    str xzr, [x12, x9, lsl #3]
    add x12, sp, #1056
    movz x9, #0
    movz x10, #0
    cbz x5, 6f
4:
    cmp x9, #120
    b.hs 8f
    add x11, x4, x10
    str x11, [x12, x9, lsl #3]
    add x9, x9, #1
5:
    ldrb w13, [x4, x10]
    add x10, x10, #1
    cmp x10, x5
    cbz w13, 11f
    b.lo 5b
    cbz xzr, 8f
11:
    b.lo 4b
6:
    str xzr, [x12, x9, lsl #3]
    mov x1, x0
    mov x0, sp
    movz x2, #0
    movz x3, #0
    add x4, sp, #32
    add x5, sp, #1056
    bl _posix_spawn
    cbnz w0, 8f
7:
    ldr w0, [sp]
    add x1, sp, #4
    movz x2, #0
    bl _waitpid
    ldr w9, [sp]
    cmp w0, w9
    b.eq 12f
    cmp w0, #0
    b.ge 8f
    bl ___error
    ldr w0, [x0]
    cmp w0, #4
    b.eq 7b
8:
    movz w0, #256
    cbz xzr, 14f
12:
    ldr w0, [sp, #4]
    lsr w9, w0, #7
    sub w9, w0, w9, lsl #7
    cmp w9, #127
    b.eq 7b
    cbnz w9, 13f
    lsr w0, w0, #8
    lsr w9, w0, #8
    sub w0, w0, w9, lsl #8
    cbz xzr, 14f
13:
    add w0, w9, #128
14:
    add sp, sp, #2080
    cbz xzr, 15f
9:
    movz w0, #256
15:
