    lsr x7, x6, #32
    cmp w6, #3
    b.lt 91f
    cmp w7, #3
    b.lt 91f
    cmp w6, w7
    b.eq 91f
    sub sp, sp, #2080
    str w6, [sp, #20]
    str w7, [sp, #24]
    cmp x1, #2
    b.lo 92f
    movz x9, #4096
    cmp x1, x9
    b.hi 92f
    sub x9, x1, #1
    ldrb w10, [x0, x9]
    cbnz w10, 92f
    movz x10, #0
1:
    ldrb w11, [x0, x10]
    cbz w11, 92f
    add x10, x10, #1
    cmp x10, x9
    b.lo 1b
    movz x9, #1, lsl #16
    cmp x3, x9
    b.hi 92f
    cmp x5, x9
    b.hi 92f

    add x12, sp, #32
    str x0, [x12]
    movz x9, #1
    movz x10, #0
    cbz x3, 4f
2:
    cmp x9, #121
    b.hs 92f
    add x11, x2, x10
    str x11, [x12, x9, lsl #3]
    add x9, x9, #1
3:
    ldrb w13, [x2, x10]
    add x10, x10, #1
    cmp x10, x3
    cbz w13, 5f
    b.lo 3b
    cbz xzr, 92f
5:
    b.lo 2b
4:
    str xzr, [x12, x9, lsl #3]

    add x12, sp, #1056
    movz x9, #0
    movz x10, #0
    cbz x5, 8f
6:
    cmp x9, #120
    b.hs 92f
    add x11, x4, x10
    str x11, [x12, x9, lsl #3]
    add x9, x9, #1
7:
    ldrb w13, [x4, x10]
    add x10, x10, #1
    cmp x10, x5
    cbz w13, 9f
    b.lo 7b
    cbz xzr, 92f
9:
    b.lo 6b
8:
    str xzr, [x12, x9, lsl #3]


    str xzr, [sp]
    ldr w0, [sp, #20]
    movz w1, #4
    bl _fcntl
    cbnz w0, 92f
    str xzr, [sp]
    ldr w0, [sp, #24]
    movz w1, #4
    bl _fcntl
    cbnz w0, 92f

    str xzr, [sp, #8]
    add x0, sp, #8
    bl _posix_spawn_file_actions_init
    cbnz w0, 92f
    add x0, sp, #8
    ldr w1, [sp, #20]
    movz w2, #0
    bl _posix_spawn_file_actions_adddup2
    cbnz w0, 93f
    add x0, sp, #8
    ldr w1, [sp, #24]
    movz w2, #1
    bl _posix_spawn_file_actions_adddup2
    cbnz w0, 93f
    add x0, sp, #16
    ldr x1, [sp, #32]
    add x2, sp, #8
    movz x3, #0
    add x4, sp, #32
    add x5, sp, #1056
    bl _posix_spawn
    cbnz w0, 93f
    add x0, sp, #8
    bl _posix_spawn_file_actions_destroy
    ldr w0, [sp, #16]
    cbz xzr, 94f
93:
    add x0, sp, #8
    bl _posix_spawn_file_actions_destroy
92:
    movz w0, #65535
    movk w0, #65535, lsl #16
94:
    add sp, sp, #2080
    cbz xzr, 95f
91:
    movz w0, #65535
    movk w0, #65535, lsl #16
95:
