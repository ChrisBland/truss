    // Pack OSStatus [0,32), byte count [32,48), and poll interest [48,64).
    ldr x9, [sp]
    ldr x10, [sp, #8]
    add sp, sp, #16
    ldr w9, [x9, #4]
    mov w0, w0
    movz x11, #32
    lslv x10, x10, x11
    orr x0, x0, x10
    movz x11, #48
    lslv x9, x9, x11
    orr x0, x0, x9
