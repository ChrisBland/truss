// Copyright Bret Taylor

//! Scoped ARM64 Linux images for the admitted TLS engine ABI.

use truss::digest::Digest;

use crate::{
    asm::ObjectCode,
    elf_sqlite::{Tables, link_scoped, seal_scoped_candidate, verify_scoped},
    host::Import,
    linux_runtime::Binding,
    linux_tls_bundle::Approval,
};

const DATA: usize = 2 * 65536;
const ENGINE_TABLES: Tables<'static> = Tables {
    symbols: &[
        "_truss_tls_engine_open",
        "_truss_tls_engine_call",
        "_truss_tls_engine_close",
    ],
    strings: b"\0truss_tls_engine_open\0truss_tls_engine_call\0truss_tls_engine_close\0$ORIGIN/libtruss_tls_engine.so.1\0$ORIGIN\0",
    dependency: b"$ORIGIN/libtruss_tls_engine.so.1\0",
    data: DATA,
    sym: DATA + 0x400,
    hash: DATA + 0x600,
    rela: DATA + 0x660,
    got: DATA + 0x800,
    pins: DATA + 0x900,
    code_limit: DATA,
    required: 0, // Different consumers use different subsets of the engine ABI.
    local: &[
        ("_clock_gettime_nsec_np", Binding::Monotonic),
        ("_write", Binding::WriteFd),
    ],
};

// Append only referenced bindings, in the order of the self-hosted encoder's
// physical host IDs. The clock and write prefix is part of the original layout.
const SELECTED_LOCAL: &[(Import, &str, Binding)] = &[
    (Import::Read, "_read", Binding::ReadFd),
    (Import::Close, "_close", Binding::CloseFd),
    (Import::Socket, "_socket", Binding::Socket),
    (Import::Recv, "_recv", Binding::Receive),
    (Import::SendNoSignal, "_send", Binding::Send),
    (Import::MemoryMap, "_mmap", Binding::Map),
    (Import::MemoryUnmap, "_munmap", Binding::Unmap),
    (Import::SocketPoll, "_poll", Binding::Poll),
    (Import::ProcessTerminate, "_kill", Binding::WorkerTerminate),
    (Import::ProcessIdentity, "_getpid", Binding::WorkerIdentity),
    (
        Import::ProcessBlockTermination,
        "_sigprocmask",
        Binding::WorkerBlockTermination,
    ),
    (
        Import::ProcessTerminationPending,
        "_sigpending",
        Binding::WorkerTerminationPending,
    ),
    (Import::SocketConnect, "_connect", Binding::Connect),
    (
        Import::SocketPendingError,
        "_getsockopt",
        Binding::SocketError,
    ),
    (Import::ProcessWait, "_waitpid", Binding::WorkerWait),
    (Import::Entropy, "_getentropy", Binding::Entropy),
    (
        Import::LinuxProcessPause,
        "_truss_linux_process_pause",
        Binding::WorkerPause,
    ),
    (Import::FileReadAt, "_pread", Binding::ReadAt),
    (Import::RegularFileLength, "_fstat", Binding::Stat),
    (Import::StoreOpenAt, "_openat", Binding::RootOpen),
    (Import::PipeCreate, "_pipe", Binding::PipeOpen),
    (
        Import::LinuxPipeWrite,
        "_truss_linux_pipe_write",
        Binding::PipeWrite,
    ),
    (Import::ProcessFork, "_fork", Binding::WorkerFork),
    (Import::ProcessParent, "_getppid", Binding::WorkerParent),
];

const ENGINE_LOCAL: &[(Import, &str, Binding)] = &[
    (Import::OpenChecked, "_open", Binding::OpenFd),
    (Import::BindIpv4, "_bind", Binding::Bind),
    (Import::Listen, "_listen", Binding::Listen),
    (Import::Accept, "_accept", Binding::Accept),
    (
        Import::GetSocketNameIpv4,
        "_getsockname",
        Binding::SocketName,
    ),
    (Import::SetSocketReuse, "_setsockopt", Binding::SocketReuse),
    (Import::SocketShutdownWrite, "_shutdown", Binding::Shutdown),
    (
        Import::LinuxPollBatch,
        "_truss_linux_poll_batch",
        Binding::PollBatch,
    ),
    (
        Import::SetIpv6Only,
        "_truss_ipv6_only",
        Binding::SocketIpv6Only,
    ),
];

// Logical aliases can share an assembly symbol while having different checked
// ABIs. Gate logical imports before lowering to symbol-only relocations.
pub(crate) fn allows_local(import: Import) -> bool {
    matches!(
        import,
        Import::ClockMonotonic | Import::Write | Import::ProcessArgc | Import::ProcessCopyArg
    ) || SELECTED_LOCAL
        .iter()
        .any(|&(operation, _, _)| operation == import)
        || matches!(
            import,
            Import::BindIpv6 | Import::SocketConnectIpv6 | Import::GetSocketNameIpv6
        )
        || ENGINE_LOCAL
            .iter()
            .any(|&(operation, _, _)| operation == import)
}

fn selected_local(code: &ObjectCode) -> Vec<(&'static str, Binding)> {
    ENGINE_TABLES
        .local
        .iter()
        .copied()
        .chain(
            SELECTED_LOCAL
                .iter()
                .chain(ENGINE_LOCAL)
                .filter(|(_, name, _)| code.external_calls.iter().any(|call| call.symbol == *name))
                .map(|&(_, name, binding)| (name, binding)),
        )
        .collect()
}

fn tables_for_code<'a>(
    local: &'a [(&'static str, Binding)],
    text_len: usize,
) -> Result<Tables<'a>, String> {
    Tables {
        local,
        ..ENGINE_TABLES
    }
    .grow_to_fit(text_len)
}

pub(crate) fn link(
    code: &ObjectCode,
    approval: Approval,
    source: Digest,
) -> Result<Vec<u8>, String> {
    let pins = [approval.lock, approval.package, approval.engine, source];
    let local = selected_local(code);
    let tables = tables_for_code(&local, code.text.len())?;
    let image = link_scoped(code, pins, &tables)?;
    verify_scoped(&image, code, pins, &tables)?;
    Ok(image)
}

pub(crate) fn verify(
    image: &[u8],
    code: &ObjectCode,
    approval: Approval,
    source: Digest,
) -> Result<(), String> {
    let pins = [approval.lock, approval.package, approval.engine, source];
    let local = selected_local(code);
    let tables = tables_for_code(&local, code.text.len())?;
    verify_scoped(image, code, pins, &tables)
}

pub(crate) fn seal_engine_candidate(
    image: &mut [u8],
    code: &ObjectCode,
    approval: Approval,
    source: Digest,
) -> Result<(), String> {
    let pins = [approval.lock, approval.package, approval.engine, source];
    let local = selected_local(code);
    let tables = Tables {
        local: &local,
        ..ENGINE_TABLES
    };
    seal_scoped_candidate(image, code, pins, tables)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::asm::ExternalCall;
    use truss::digest::sha256;

    #[test]
    fn rustls_engine_elf_links_only_the_scoped_backend() {
        let code = crate::asm::assemble(
            ".text\n.globl _main\n.p2align 2\n_main:\n\
             bl _truss_tls_engine_open\nbl _truss_tls_engine_call\nbl _truss_tls_engine_close\nret\n",
        )
        .unwrap();
        let approval = Approval {
            lock: sha256(b"native"),
            package: sha256(b"package"),
            engine: sha256(b"engine"),
        };
        let source = sha256(b"source");
        let image = link(&code, approval, source).unwrap();
        verify(&image, &code, approval, source).unwrap();
        assert!(
            image
                .windows(ENGINE_TABLES.dependency.len())
                .any(|bytes| bytes == ENGINE_TABLES.dependency)
        );
        assert!(
            !image
                .windows(b"libssl.so".len())
                .any(|bytes| bytes == b"libssl.so")
        );
    }

    #[test]
    fn rustls_engine_links_only_its_added_credential_and_transport_thunks() {
        let mut assembly =
            String::from(".text\n.globl _main\n.p2align 2\n_main:\nbl _truss_tls_engine_open\n");
        for &(operation, name, _) in ENGINE_LOCAL {
            assert!(allows_local(operation));
            assembly.push_str(&format!("bl {name}\n"));
        }
        assembly.push_str("ret\n");
        let code = crate::asm::assemble(&assembly).unwrap();
        let approval = Approval {
            lock: sha256(b"native"),
            package: sha256(b"package"),
            engine: sha256(b"engine"),
        };
        let source = sha256(b"source");
        let image = link(&code, approval, source).unwrap();
        verify(&image, &code, approval, source).unwrap();
        for operation in [
            Import::BindUnix,
            Import::SocketConnectUnix,
            Import::LinuxUdpSocket,
            Import::FileWriteAt,
        ] {
            assert!(!allows_local(operation));
        }
        for operation in [
            Import::BindIpv6,
            Import::SocketConnectIpv6,
            Import::GetSocketNameIpv6,
        ] {
            assert!(allows_local(operation));
        }
        let mut forbidden = code;
        forbidden.external_calls[1].symbol = "_pwrite".into();
        assert!(link(&forbidden, approval, source).is_err());
    }

    #[test]
    fn rustls_engine_seal_checks_candidate_layout_and_evidence() {
        let assemble = |prefix| {
            crate::asm::assemble(&format!(
                ".text\n.globl _main\n.p2align 2\n_main:\n{prefix}\
                 bl _truss_tls_engine_open\nbl _truss_ipv6_only\nret\n"
            ))
            .unwrap()
        };
        let checked = assemble("");
        let producer = assemble("mov x0, x0\n");
        let approval = Approval {
            lock: sha256(b"native"),
            package: sha256(b"package"),
            engine: sha256(b"engine"),
        };
        let source = sha256(b"source");
        let zero = Digest::from_bytes([0; 32]);
        let local = selected_local(&producer);
        let tables = tables_for_code(&local, producer.text.len()).unwrap();
        let raw = link_scoped(&producer, [zero, approval.package, zero, source], &tables).unwrap();
        let mut sealed = raw.clone();
        seal_engine_candidate(&mut sealed, &checked, approval, source).unwrap();
        verify(&sealed, &producer, approval, source).unwrap();

        for offset in [
            64 + 2 * 56 + 32,               // RX size.
            576 + 31,                       // Entry branch range.
            620 + producer.text.len() + 20, // First backend thunk.
            tables.data + 8,                // DT_NEEDED string index.
            tables.pins,
            tables.pins + 32,
            tables.pins + 64,
            tables.pins + 96,
        ] {
            let mut changed = raw.clone();
            changed[offset] ^= 1;
            assert!(seal_engine_candidate(&mut changed, &checked, approval, source).is_err());
        }
        assert!(
            seal_engine_candidate(&mut raw[..18].to_vec(), &checked, approval, source).is_err()
        );
    }

    #[test]
    fn rustls_engine_dynamic_text_preserves_exact_pages_and_scoped_calls() {
        let mut symbols = vec!["__NSGetArgv", "_truss_tls_engine_open"];
        symbols.extend(SELECTED_LOCAL.iter().rev().map(|&(_, name, _)| name));
        let local_words = ENGINE_TABLES
            .local
            .iter()
            .map(|&(_, binding)| binding.words().len())
            .chain(
                SELECTED_LOCAL
                    .iter()
                    .map(|&(_, _, binding)| binding.words().len()),
            )
            .sum::<usize>();
        let small_code_len = DATA - 620 - 20 - ENGINE_TABLES.symbols.len() * 12 - 4 * local_words;
        let mut code = ObjectCode {
            text: 0xd503_201f_u32.to_le_bytes().repeat(small_code_len / 4),
            entry_offset: 0,
            external_calls: Vec::new(),
        };
        for (index, symbol) in symbols.iter().enumerate() {
            code.text[4 * index..4 * index + 4].copy_from_slice(&0x9400_0000_u32.to_le_bytes());
            code.external_calls.push(ExternalCall {
                offset: 4 * index as u32,
                symbol: (*symbol).into(),
            });
        }
        let approval = Approval {
            lock: sha256(b"native"),
            package: sha256(b"package"),
            engine: sha256(b"shim"),
        };
        let source = sha256(b"source");
        let pins = [approval.lock, approval.package, approval.engine, source];
        let small = link(&code, approval, source).unwrap();
        assert_eq!(small.len(), 4 * 65536);
        code.text.extend_from_slice(&0xd503_201f_u32.to_le_bytes());
        let large = link(&code, approval, source).unwrap();
        let locals = selected_local(&code);
        let tables = tables_for_code(&locals, code.text.len()).unwrap();
        assert_eq!(large.len(), 5 * 65536);
        assert_eq!(tables.data, 3 * 65536);
        assert_eq!(tables.got, 3 * 65536 + 0x800);
        assert_eq!(tables.pins, 3 * 65536 + 0x900);
        assert!(verify_scoped(&small, &code, pins, &tables).is_err());
        let mut target =
            620 + code.text.len() + 20 + ENGINE_TABLES.symbols.len() * 12 + (22 + 3) * 4;
        for (index, &(_, _, binding)) in SELECTED_LOCAL.iter().enumerate() {
            let site = 620 + 4 * (symbols.len() - 1 - index);
            let branch = u32::from_le_bytes(large[site..site + 4].try_into().unwrap());
            assert_eq!(branch, 0x9400_0000 | ((target - site) / 4) as u32);
            for (offset, word) in binding.words().iter().enumerate() {
                assert_eq!(
                    &large[target + 4 * offset..target + 4 * offset + 4],
                    &word.to_le_bytes()
                );
            }
            let mut changed = large.clone();
            changed[target] ^= 1;
            assert!(verify_scoped(&changed, &code, pins, &tables).is_err());
            target += 4 * binding.words().len();
        }
        for offset in [
            64 + 3 * 56 + 8,  // Relocation data PT_LOAD.
            64 + 4 * 56 + 8,  // Writable startup PT_LOAD.
            64 + 7 * 56 + 8,  // RELRO.
            584,              // Entry's startup-page ADRP.
            target,           // Gap from executable text to relocation data.
            tables.got,       // Unbound GOT cell.
            tables.pins + 96, // Exact source identity.
        ] {
            let mut changed = large.clone();
            changed[offset] ^= 1;
            assert!(verify_scoped(&changed, &code, pins, &tables).is_err());
        }
        assert!(tables_for_code(&locals, 1 << 27).is_err());
        assert!(tables_for_code(&locals, usize::MAX).is_err());
        code.external_calls[2].symbol = "_pwrite".into();
        assert!(link(&code, approval, source).is_err());
        assert!(allows_local(Import::SocketConnect));
        assert!(allows_local(Import::SocketConnectIpv6));
        for operation in [
            Import::FileReadAt,
            Import::RegularFileLength,
            Import::StoreOpenAt,
            Import::PipeCreate,
            Import::LinuxPipeWrite,
            Import::ProcessFork,
            Import::ProcessParent,
        ] {
            assert!(allows_local(operation), "{operation:?}");
        }
        for operation in [
            Import::FileWriteAt,
            Import::StoreUnlinkAt,
            Import::StoreRenameAt,
        ] {
            assert!(!allows_local(operation), "{operation:?}");
        }
    }
}
