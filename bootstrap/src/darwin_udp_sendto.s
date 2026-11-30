    movz x9, #65527
    cmp x2, x9
    b.hi 1f
    cmp x4, #16
    b.eq 2f
    cmp x4, #28
    b.ne 1f
2:
    ldrb w9, [x3]
    cmp w9, w4
    b.ne 1f
    mov x5, x4
    mov x4, x3
    movz w3, #8, lsl #16
    bl _sendto
    cbz xzr, 3f
1:
    movz x0, #0
    sub x0, x0, #2
3:
