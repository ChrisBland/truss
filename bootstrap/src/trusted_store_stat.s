    cmp x2, #144
    b.lo 1f
    bl _fstat
    cbz xzr, 2f
1:
    movz w0, #65535
    movk w0, #65535, lsl #16
2:
