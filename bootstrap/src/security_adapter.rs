// Copyright Bret Taylor

//! Darwin ARM64 projections for owned Secure Transport contexts.

use super::Import;

pub(crate) fn emit_security_projection(code: &mut String, import: Import) -> bool {
    let projection = match import {
        Import::CfDataCreate => {
            "    lsr x9, x1, #63\n    cbnz x9, 3f\n    mov x2, x1\n    mov x1, x0\n\
             movz x0, #0\n    bl _CFDataCreate\n    cbz xzr, 4f\n3:\n    movz x0, #0\n4:\n"
        }
        Import::CfArrayCreateOne => {
            "    sub sp, sp, #16\n    str x0, [sp]\n    movz x0, #0\n    add x1, sp, #0\n\
             movz x2, #1\n    movz x3, #0\n    bl _CFArrayCreate\n    add sp, sp, #16\n"
        }
        Import::SecCertificateCreate => {
            "    mov x1, x0\n    movz x0, #0\n    bl _SecCertificateCreateWithData\n"
        }
        Import::SecKeychainOpen => {
            "    cbz x1, 3f\n    sub x9, x1, #1\n    ldrb w9, [x0, x9, lsl #0]\n\
             cbnz x9, 3f\n    sub sp, sp, #16\n    str xzr, [sp]\n    add x1, sp, #0\n\
             bl _SecKeychainOpen\n    ldr x9, [sp]\n    cmp w0, #0\n    csel x0, x9, xzr, eq\n\
             add sp, sp, #16\n    cbz xzr, 4f\n3:\n    movz x0, #0\n4:\n"
        }
        Import::SecIdentityFind => {
            "    sub sp, sp, #16\n    str xzr, [sp]\n    add x2, sp, #0\n\
             bl _SecIdentityCreateWithCertificate\n    ldr x9, [sp]\n    cmp w0, #0\n\
             csel x0, x9, xzr, eq\n    add sp, sp, #16\n"
        }
        Import::SslServerContext => {
            "    movz x0, #0\n    movz x1, #0\n    movz x2, #0\n    bl _SSLCreateContext\n"
        }
        Import::SslMinimumTls12 => "    movz x1, #8\n    bl _SSLSetProtocolVersionMin\n",
        Import::TlsSocketAllocate => {
            "    str x0, [sp, #-16]!\n    movz x0, #8\n    bl _malloc\n\
             ldr x9, [sp], #16\n    cbz x0, 1f\n    str x9, [x0]\n1:\n"
        }
        Import::SslAttachSocket => include_str!("tls_socket_callbacks.s"),
        Import::SslHandshake | Import::SslClose => {
            code.push_str("    str x1, [sp, #-16]!\n    str wzr, [x1, #4]\n");
            if import == Import::SslHandshake {
                code.push_str("    bl _SSLHandshake\n");
            } else {
                code.push_str("    bl _SSLClose\n");
            }
            "    ldr x9, [sp], #16\n    ldr w9, [x9, #4]\n    mov w0, w0\n\
                 movz x10, #32\n    lslv x9, x9, x10\n    orr x0, x0, x9\n"
        }
        Import::SslRead | Import::SslWrite => {
            code.push_str(include_str!("tls_socket_transfer_start.s"));
            if import == Import::SslRead {
                code.push_str("    bl _SSLRead\n");
            } else {
                code.push_str("    bl _SSLWrite\n");
            }
            include_str!("tls_socket_transfer_end.s")
        }
        _ => return false,
    };
    code.push_str(projection);
    true
}
