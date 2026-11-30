// Copyright Bret Taylor

//! Static Linux entry and counted reads of initial amd64 process arguments.

// The private amd64 ABI reserves R12 while running the program. Linux
// supplies a live stack vector with argc immediately followed by argv.
pub(super) const ENTRY_STACK: &[u8] = &[0x49, 0x89, 0xe4]; // mov r12, rsp

pub(super) const COUNT: &[u8] = &[
    0x49, 0x8b, 0x04, 0x24, // mov rax, [r12]
    0xc3, // ret
];

// RDI is the argument index, RSI the exclusive output pointer and RDX its
// extent. Return zero for absence, a count including NUL for success, or
// extent + 1 for truncation. An empty offer performs no copies.
pub(super) const COPY: &[u8] = &[
    0x49, 0x3b, 0x3c, 0x24, // cmp rdi, [r12] (argc)
    0x73, 0x20, // jae absent
    0x4d, 0x8b, 0x44, 0xfc, 0x08, // mov r8, [r12 + rdi*8 + 8] (argv[index])
    0x31, 0xc0, // xor eax, eax (copied count)
    0x48, 0x39, 0xd0, // copy: cmp rax, rdx
    0x73, 0x0f, // jae truncated
    0x41, 0x8a, 0x0c, 0x00, // mov cl, [r8 + rax]
    0x88, 0x0c, 0x06, // mov [rsi + rax], cl
    0x48, 0xff, 0xc0, // inc rax
    0x84, 0xc9, // test cl, cl
    0x75, 0xed, // jne copy
    0xc3, // ret
    0x48, 0x8d, 0x42, 0x01, // truncated: lea rax, [rdx + 1]
    0xc3, // ret
    0x31, 0xc0, // absent: xor eax, eax
    0xc3, // ret
];
