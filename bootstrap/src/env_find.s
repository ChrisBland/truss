    cbz x1, 9f
    cmp x1, #255
    b.hi 9f
    cbz x2, 9f
    movz x3, #4096
1:
    ldr x4, [x2]
    cbz x4, 9f
    movz x5, #0
2:
    cmp x5, x1
    b.hs 3f
    ldrb w6, [x4, x5]
    cbz w6, 4f
    ldrb w7, [x0, x5]
    cmp w6, w7
    b.ne 4f
    add x5, x5, #1
    cbz xzr, 2b
3:
    ldrb w6, [x4, x5]
    cmp w6, #61
    b.ne 4f
    add x0, x4, x5
    add x0, x0, #1
    cbz xzr, 10f
4:
    add x2, x2, #8
    subs x3, x3, #1
    b.ne 1b
    movz x0, #1
    cbz xzr, 10f
9:
    movz x0, #0
10:
