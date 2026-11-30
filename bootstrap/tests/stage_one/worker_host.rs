use super::*;
use std::{io::Write, process::Stdio};

const PROVIDER: &str = r#"
implementation Darwin of WorkerProbe {
    const ERROR: UInt32 = 4294967295
    const WORD32: UnsignedWord = 4294967296

    external function socket(domain: UInt32, kind: UInt32, protocol: UInt32) -> UInt32 effects { host_io } = "socket";
    external function close(fd: UInt32) -> UInt32 effects { host_io } = "close";
    external function nonblocking(fd: UInt32) -> UInt32 effects { host_io } = "set_socket_nonblocking";
    external function poll_socket(fd: UInt32, events: UInt16, milliseconds: UInt32) -> UInt32 effects { host_io } = "socket_poll";
    external function shutdown_write(fd: UInt32) -> UInt32 effects { host_io } = "socket_shutdown_write";

    external function fork_child() -> UInt32 effects { host_io } = "process_fork";
    external function child_wait(pid: UInt32, nonblocking: Bool) -> UnsignedWord effects { host_io } = "process_wait";
    external function child_stop(pid: UInt32, force: Bool) -> UInt32 effects { host_io } = "process_terminate";
    external function child_exit(status: UInt8) -> () effects { host_io } = "process_exit";
    external function identity() -> UInt32 effects { host_io } = "process_identity";
    external function parent_id() -> UInt32 effects { host_io } = "process_parent";
    external function pause(milliseconds: UInt32) -> UInt32 effects { host_io } = "process_pause";
    external function block_termination() -> UInt32 effects { host_io } = "process_block_termination";
    external function pending_termination() -> UInt32 effects { host_io } = "process_termination_pending";

    function exercise() -> UInt8 {
        let fd = socket(2, 1, 0)
        if fd == ERROR { return 1 }
        if nonblocking(fd) != 0 {
            close(fd);
            return 2
        }
        if poll_socket(0, 1, 1000) != 1 or poll_socket(ERROR, 1, 2) != 0 {
            close(fd);
            return 3
        }
        if close(fd) != 0 or block_termination() != 0 or pending_termination() != 0 { return 4 }
        if shutdown_write(ERROR) != ERROR { return 10 }

        let supervisor = identity()
        let child = fork_child()
        if child == ERROR { return 5 }
        if child == 0 {
            if parent_id() != supervisor { child_exit(19) }
            child_exit(37)
        }
        let status = child_wait(child, false)
        if status modulo WORD32 != UnsignedWord(child) or status / WORD32 != 37 * 256 { return 6 }

        let stopped = fork_child()
        if stopped == ERROR { return 7 }
        if stopped == 0 {
            pause(5000);
            child_exit(83)
        }
        let running = child_wait(stopped, true)
        if running != 0 { return 8 }
        let signaled = child_stop(stopped, true)
        let killed = child_wait(stopped, false)
        if signaled != 0 or killed modulo WORD32 != UnsignedWord(stopped) or killed / WORD32 != 9 {
            return 9
        }
        0
    }
}
"#;

#[test]
fn both_compilers_run_audited_socket_and_worker_adapters() {
    let fixture = Fixture::new();
    let c1 = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("worker-probe");
    let contract = package.join("packages/test/worker-probe/1.0.0");
    let provider = package.join("packages/test/darwin-worker-probe/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "worker-probe" {
    requires WorkerProbe from "test/worker-probe" version "1.0.0"
    bind WorkerProbe to provider "test/darwin-worker-probe" version "1.0.0"
}"#,
    )
    .unwrap();
    let source = package.join("main.truss");
    fs::write(
        &source,
        "function main() -> UInt8 imports Probe = WorkerProbe effects { host_io } { Probe.exercise() }",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/worker-probe\" {}",
    )
    .unwrap();
    fs::write(
        contract.join("module.truss"),
        "contract WorkerProbe { function exercise() -> UInt8 effects { host_io } }",
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"test/darwin-worker-probe\" {}",
    )
    .unwrap();
    fs::write(provider.join("module.truss"), PROVIDER).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let invoke = |compiler: &Path, args: &[&OsStr]| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args)
            .output()
            .unwrap()
    };
    for (index, compiler) in [c0, c1.as_path()].into_iter().enumerate() {
        let image = fixture.0.join(format!("worker-probe-{index}"));
        succeed(invoke(
            compiler,
            &["build".as_ref(), "-o".as_ref(), image.as_os_str()],
        ));
        let mut process = Command::new(&image).stdin(Stdio::piped()).spawn().unwrap();
        let mut pipe = process.stdin.take().unwrap();
        pipe.write_all(b"X").unwrap();
        let status = process.wait().unwrap();
        assert!(status.success(), "{compiler:?}: {status}");
        if compiler == c1 {
            let report = String::from_utf8(succeed(invoke(
                c0,
                &[
                    "verify".as_ref(),
                    "--host".as_ref(),
                    "--image".as_ref(),
                    image.as_os_str(),
                ],
            )))
            .unwrap();
            for assumption in [
                "poll.bounded",
                "ioctl.nonblocking",
                "shutdown.write-half",
                "fork",
                "waitpid",
                "kill.child-termination",
                "_exit",
                "getpid",
                "getppid",
                "sigprocmask.termination-mask",
                "sigpending",
            ] {
                assert!(
                    report.contains(&format!("assumption darwin.libSystem.{assumption}.v1")),
                    "{report}"
                );
            }
        }
    }
    fs::write(
        &source,
        r#"external function fork_child() -> UInt32 effects { host_io } = "process_fork";
function main() -> UInt8 { 0 }"#,
    )
    .unwrap();
    for compiler in [c0, c1.as_path()] {
        let rejected = invoke(compiler, &["check".as_ref()]);
        assert!(!rejected.status.success(), "{rejected:?}");
    }
}
