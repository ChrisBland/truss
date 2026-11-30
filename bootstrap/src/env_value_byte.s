    cmp x0, #1
    b.ls 1f
    movz x9, #65535
    cmp x1, x9
    b.hi 1f
    ldrb w0, [x0, x1]
    cbz xzr, 2f
1:
    movz x0, #0
2:
