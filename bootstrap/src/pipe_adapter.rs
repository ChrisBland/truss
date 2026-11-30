// Copyright Bret Taylor

//! ARM64 projections from the pipe provider's scalar ABI.

use super::Import;

pub(crate) fn emit_pipe_projection(code: &mut String, import: Import) -> bool {
    match import {
        Import::PipeCreate => {
            // Darwin and Linux write descriptors as two adjacent signed int
            // slots. On success their little-endian lanes form one scalar.
            code.push_str(concat!(
                "    sub sp, sp, #16\n",
                "    str xzr, [sp]\n",
                "    add x0, sp, #0\n",
                "    bl _pipe\n",
                "    cmp w0, #0\n",
                "    ldr x0, [sp]\n",
                "    movz x9, #0\n",
                "    sub x9, x9, #1\n",
                "    csel x0, x0, x9, eq\n",
                "    add sp, sp, #16\n",
            ));
        }
        Import::PipeNoSignal => {
            // Darwin's variadic third argument lives on the aligned stack.
            code.push_str(concat!(
                "    sub sp, sp, #16\n",
                "    movz x9, #1\n",
                "    str w9, [sp]\n",
                "    movz x1, #73\n", // F_SETNOSIGPIPE
                "    bl _fcntl\n",
                "    add sp, sp, #16\n",
            ));
        }
        _ => return false,
    }
    true
}
