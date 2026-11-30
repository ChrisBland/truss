.text
.globl truss_native_probe
.type truss_native_probe, %function
truss_native_probe:
    mov w0, #42
    ret
.size truss_native_probe, . - truss_native_probe
.section .note.GNU-stack,"",%progbits
