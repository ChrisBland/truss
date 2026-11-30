    cmp x1, #8
    b.lo 1f
    cmp x1, #128
    b.hi 1f
    and x9, x1, #7
    cbnz x9, 1f
    and x9, x0, #3
    cbnz x9, 1f
    cmp w2, #50
    b.hi 1f
    lsr x1, x1, #3
    bl _poll
    cbz xzr, 2f
1:
    movz w0, #65514
    movk w0, #65535, lsl #16
2:
