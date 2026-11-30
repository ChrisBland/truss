// Copyright Bret Taylor

// Source for the static Linux thunks emitted by both compilers. Each
// entry is position-independent and uses the AMD64 System V convention.
.intel_syntax noprefix
.text

.set STACK_GUARD, 0x10000
.set STACK_TOP, STACK_GUARD + 0x100000
.set THREAD_MAPPING, STACK_TOP + 0x1000
.set THREAD_FLAGS, 0x350f00 // VM | FS | FILES | SIGHAND | THREAD | SYSVSEM | PARENT_SETTID | CHILD_CLEARTID

.macro entry name
    .global \name
    .type \name, @function
\name:
.endm

.macro end name
    .size \name, . - \name
.endm

// RDI points to the worker adapter, RSI holds its context. The handle
// points to the kernel-cleared TID above the child stack.
entry thread_spawn
    push r13
    push r14
    push r15
    mov r14, rdi
    mov r15, rsi
    xor edi, edi
    mov esi, THREAD_MAPPING
    mov edx, 3                          // PROT_READ | PROT_WRITE
    mov r10d, 0x22                      // MAP_PRIVATE | MAP_ANONYMOUS
    mov r8, -1
    xor r9d, r9d
    mov eax, 9                          // mmap
    syscall
    test rax, rax
    js .Lspawn_fail
    mov r13, rax
    mov rdi, rax
    mov esi, STACK_GUARD
    xor edx, edx                        // PROT_NONE
    mov eax, 10                         // mprotect
    syscall
    test rax, rax
    jne .Lspawn_unmap
    mov edi, THREAD_FLAGS
    lea rsi, [r13 + STACK_TOP]
    mov rdx, rsi                        // Parent TID address.
    mov r10, rsi                        // Child clear-TID address.
    xor r8d, r8d                        // No new TLS base.
    mov eax, 56                         // clone
    syscall
    test rax, rax
    jz .Lspawn_child
    js .Lspawn_unmap
    lea rax, [r13 + STACK_TOP]
    jmp .Lspawn_return
.Lspawn_child:
    mov rdi, r15
    call r14                            // Runs on the mapped child stack.
    mfence                              // Publish results before TID clearing.
    xor edi, edi
    mov eax, 60                         // exit this thread
    syscall
    ud2
.Lspawn_unmap:
    mov rdi, r13
    mov esi, THREAD_MAPPING
    mov eax, 11                         // munmap
    syscall
    test rax, rax
    jne .Lspawn_trap
.Lspawn_fail:
    xor eax, eax
.Lspawn_return:
    pop r15
    pop r14
    pop r13
    ret
.Lspawn_trap:
    ud2
end thread_spawn

// The kernel writes zero and wakes a non-private futex at thread exit.
// Wait for that transition before releasing the guard, stack and TID.
entry thread_join
.Ljoin_poll:
    mov edx, dword ptr [rdi]
    test edx, edx
    jz .Ljoin_release
    xor esi, esi                        // FUTEX_WAIT
    xor r10d, r10d                      // No timeout.
    xor r8d, r8d
    xor r9d, r9d
    mov eax, 202                        // futex
    syscall
    test rax, rax
    jz .Ljoin_poll
    cmp rax, -4                         // EINTR
    je .Ljoin_poll
    cmp rax, -11                        // EAGAIN
    je .Ljoin_poll
    ud2
.Ljoin_release:
    sub rdi, STACK_TOP
    mov esi, THREAD_MAPPING
    mov eax, 11
    syscall
    test rax, rax
    jne .Ljoin_trap
    ret
.Ljoin_trap:
    ud2
end thread_join

// A zeroed 32-bit lock word holds either zero or one. Release wakes one
// waiter even if an arriving contender acquired the lock in the interim.
entry mutex_try_lock
    xor eax, eax
    mov ecx, 1
    lock cmpxchg dword ptr [rdi], ecx
    sete al
    movzx eax, al
    ret
end mutex_try_lock

entry mutex_lock
.Llock_poll:
    mov eax, 1
    xchg dword ptr [rdi], eax
    test eax, eax
    jz .Llock_done
    mov esi, 128                        // FUTEX_WAIT_PRIVATE
    mov edx, 1
    xor r10d, r10d
    xor r8d, r8d
    xor r9d, r9d
    mov eax, 202
    syscall
    test rax, rax
    jz .Llock_poll
    cmp rax, -4
    je .Llock_poll
    cmp rax, -11
    je .Llock_poll
    ud2
.Llock_done:
    ret
end mutex_lock

entry mutex_unlock
    mov dword ptr [rdi], 0
    mov esi, 129                        // FUTEX_WAKE_PRIVATE
    mov edx, 1
    xor r10d, r10d
    xor r8d, r8d
    xor r9d, r9d
    mov eax, 202
    syscall
    test rax, rax
    js .Lunlock_trap
    ret
.Lunlock_trap:
    ud2
end mutex_unlock

// Single-producer, single-consumer ring. Cursor and close flag accesses
// are aligned 64-bit MOVs, using x86 load-acquire and store-release order.
.set HEAD, 0
.set TAIL, 8
.set SENDER_CLOSED, 16
.set RECEIVER_CLOSING, 24
.set HEADER_BYTES, 32

// RDI capacity, RSI payload stride. Return base and slots, or zero
// and AllocationError. One spare slot distinguishes empty from full.
entry channel_create
    inc rdi
    jz .Lchannel_overflow
    mov rax, rdi
    mul rsi
    test rdx, rdx
    jnz .Lchannel_overflow
    add rax, HEADER_BYTES
    jc .Lchannel_overflow
    js .Lchannel_overflow
    push rdi
    mov rsi, rax
    xor edi, edi
    mov edx, 3
    mov r10d, 0x22
    mov r8, -1
    xor r9d, r9d
    mov eax, 9
    syscall
    pop rdx
    test rax, rax
    js .Lchannel_unavailable
    ret
.Lchannel_overflow:
    xor eax, eax
    xor edx, edx
    ret
.Lchannel_unavailable:
    xor eax, eax
    mov edx, 1
    ret
end channel_create

// RDI base, RSI slot count, RDX packed payload buffer, RCX stride.
entry channel_send
    cmp qword ptr [rdi + RECEIVER_CLOSING], 0
    jne .Lsend_closed
    mov r8, rdi
    mov rax, qword ptr [rdi + TAIL]
    lea r9, [rax + 1]
    xor r10d, r10d
    cmp r9, rsi
    cmove r9, r10
    cmp r9, qword ptr [rdi + HEAD]
    je .Lsend_full
    imul rax, rcx
    lea rdi, [r8 + rax + HEADER_BYTES]
    mov rsi, rdx
    rep movsb
    mov qword ptr [r8 + TAIL], r9
    xor eax, eax
    ret
.Lsend_full:
    mov eax, 1
    ret
.Lsend_closed:
    mov eax, 2
    ret
end channel_send

entry channel_receive
    mov r8, rdi
    mov r10, qword ptr [rdi + SENDER_CLOSED]  // Observe close before tail.
    mov rax, qword ptr [rdi + HEAD]
    cmp rax, qword ptr [rdi + TAIL]
    je .Lreceive_empty
    lea r9, [rax + 1]
    xor r10d, r10d
    cmp r9, rsi
    cmove r9, r10
    imul rax, rcx
    lea rsi, [r8 + rax + HEADER_BYTES]
    mov rdi, rdx
    mov qword ptr [rdi], 0                  // Pad a narrow scalar to a word.
    rep movsb
    mov qword ptr [r8 + HEAD], r9
    xor eax, eax
    ret
.Lreceive_empty:
    lea rax, [r10 + 1]
    ret
end channel_receive

// RDI base, RSI slot count, RDX stride. A busy receiver remains live.
entry channel_reclaim
    cmp qword ptr [rdi + SENDER_CLOSED], 0
    je .Lreclaim_busy
    mov rcx, qword ptr [rdi + TAIL]
    cmp qword ptr [rdi + HEAD], rcx
    jne .Lreclaim_busy
    imul rsi, rdx
    add rsi, HEADER_BYTES
    mov eax, 11
    syscall
    test rax, rax
    jne .Lreclaim_trap
    ret
.Lreclaim_busy:
    mov eax, 1
    ret
.Lreclaim_trap:
    ud2
end channel_reclaim

.section .note.GNU-stack,"",@progbits
