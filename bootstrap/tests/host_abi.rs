#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

use std::{
    fs::{self, File},
    os::unix::fs::PermissionsExt,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT_FIXTURE: AtomicUsize = AtomicUsize::new(0);

struct Package(PathBuf);

impl Package {
    fn new() -> Self {
        let root = loop {
            let id = NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed);
            let root = std::env::temp_dir().join(format!("truss-host-{}-{id}", std::process::id()));
            match fs::create_dir(&root) {
                Ok(()) => break root,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create test directory: {error}"),
            }
        };
        fs::write(root.join("package.truss"), "package \"test\" {}").unwrap();
        Self(root)
    }

    fn truss(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&self.0)
            .env("PATH", "/nonexistent")
            .args(args)
            .output()
            .unwrap()
    }

    fn install_source(&self, source: &str) {
        fs::write(self.0.join("main.truss"), source).unwrap();
        assert_success(&self.truss(&["lock"]));
    }

    fn build(&self, source: &str) -> Command {
        self.install_source(source);
        assert_success(&self.truss(&["build", "-o", "program"]));
        let mut command = Command::new(self.0.join("program"));
        command.current_dir(&self.0);
        command
    }
}

impl Drop for Package {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_success(output: &Output) {
    assert!(
        output.status.success(),
        "exit {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
}

const READ_WRITE: &str = r#"
external function os_read(fd: UInt32, bytes: &mutable Slice<UInt8>) -> UnsignedWord
    effects { host_io, write(bytes) } = "read";
external function os_write(fd: UInt32, bytes: &Slice<UInt8>) -> UnsignedWord
    effects { read(bytes), host_io } = "write";
"#;

#[test]
fn native_external_calls_pass_checked_slice_extent_and_record_assumptions() {
    let package = Package::new();
    let source = format!(
        "{READ_WRITE}{}",
        r#"
function copy(buffer: &mutable Slice<UInt8>) -> UInt8
    effects { host_io, read(buffer), write(buffer) }
{
    if os_read(0, &mutable buffer[2..6]) != 4 { return 1 }
    if buffer[1] != 0 or buffer[6] != 0 { return 2 }
    if os_write(1, &buffer[2..6]) != 4 { return 3 }
    0
}

function main() -> UInt8 effects { host_io } {
    let mutable bytes: [UInt8; 8] = [0; 8]
    copy(&mutable bytes)
}
"#
    );
    let input = package.0.join("input");
    fs::write(&input, b"truss!").unwrap();
    let output = package
        .build(&source)
        .stdin(File::open(input).unwrap())
        .output()
        .unwrap();
    assert_success(&output);
    assert_eq!(output.stdout, b"trus");
    let program = fs::read(package.0.join("program")).unwrap();
    for assumption in [
        b"darwin.libSystem.read.exclusive-byte-span.v1".as_slice(),
        b"darwin.libSystem.write.shared-byte-span.v1".as_slice(),
    ] {
        assert!(
            program
                .windows(assumption.len())
                .any(|bytes| bytes == assumption)
        );
    }
}

#[test]
fn native_external_calls_marshal_darwin_paths_modes_and_directory_attributes() {
    let package = Package::new();
    let source = format!(
        "{READ_WRITE}{}",
        r#"
external function os_open(path: &Slice<UInt8>, flags: UInt32, mode: UInt16) -> UInt32
    effects { host_io, read(path) } = "open";
external function os_temp(path: &mutable Slice<UInt8>) -> UInt32
    effects { host_io, read(path), write(path) } = "mkstemp";
external function os_rename(old: &Slice<UInt8>, next: &Slice<UInt8>) -> UInt32
    effects { host_io, read(old), read(next) } = "rename";
external function os_close(fd: UInt32) -> UInt32 effects { host_io } = "close";
external function os_chmod(fd: UInt32, mode: UInt16) -> UInt32 effects { host_io } = "fchmod";
external function os_entries(
    fd: UInt32, attrs: &Slice<UInt32>, output: &mutable Slice<UInt8>, options: UnsignedWord
) -> UInt32 effects { host_io, read(attrs), write(output) } = "getattrlistbulk";

function main() -> UInt8 effects { host_io } {
    let mutable temp: [UInt8; 8] = ['a', 'X', 'X', 'X', 'X', 'X', 'X', 0]
    let final: [UInt8; 2] = ['b', 0]
    let temp_fd = os_temp(&mutable temp)
    if temp_fd == 4294967295 { return 1 }
    if os_write(temp_fd, &"abc") != 3 { return 2 }
    if os_chmod(temp_fd, 493) != 0 { return 3 }
    if os_close(temp_fd) != 0 { return 4 }
    if os_rename(&temp, &final) != 0 { return 5 }
    let fd = os_open(&final, 0, 0)
    if fd == 4294967295 { return 6 }
    let mutable payload: [UInt8; 3] = [0; 3]
    if os_read(fd, &mutable payload) != 3 or payload[2] != 'c' { return 7 }
    if os_close(fd) != 0 { return 8 }

    let new_fd = os_open(&['c', 0], 2561, 416)
    if new_fd == 4294967295 or os_close(new_fd) != 0 { return 9 }

    let directory = os_open(&['.', 0], 1048576, 0)
    if directory == 4294967295 { return 10 }
    let attrs: [UInt32; 6] = [5, 2147483649, 0, 0, 0, 0]
    let mutable entries: [UInt8; 4096] = [0; 4096]
    let count = os_entries(directory, &attrs, &mutable entries, 0)
    if count == 4294967295 or count == 0 { return 11 }
    if os_close(directory) != 0 { return 12 }
    if os_close(4294967295) != 4294967295 { return 13 }
    0
}
"#
    );
    let output = package.build(&source).output().unwrap();
    assert_success(&output);
    assert_eq!(fs::read(package.0.join("b")).unwrap(), b"abc");
    let permissions = |name| {
        fs::metadata(package.0.join(name))
            .unwrap()
            .permissions()
            .mode()
    };
    assert_eq!(permissions("b") & 0o777, 0o755);
    // A stricter umask can remove permissions from the variadic open mode.
    assert_eq!(permissions("c") & !0o640 & 0o777, 0);
}

#[test]
fn external_calls_require_audited_symbols_signatures_and_effects() {
    let package = Package::new();
    let valid = r#"external function get(fd: UInt32, bytes: &mutable Slice<UInt8>) -> UnsignedWord
        effects { host_io, write(bytes) } = "read";"#;
    let main = "function main() -> UInt8 { 0 }";
    let cases = [
        (
            format!("{valid}\n{main}").replace("\"read\"", "\"not_allowed\""),
            "unsupported external function",
        ),
        (
            format!("{valid}\n{main}").replace("UInt32", "UnsignedWord"),
            "audited signature",
        ),
        (
            format!("{valid}\n{main}").replace("write(bytes)", "read(bytes)"),
            "audited effects",
        ),
        (
            format!("{valid}\n{main}").replace("host_io, ", ""),
            "audited effects",
        ),
        (
            format!("{valid}\n{main}").replace("effects {", "terminates effects {"),
            "may only declare effects",
        ),
        (
            format!("{valid}\n{main}").replace("\"read\"", "\"_NSGetArgv\""),
            "unsupported external function",
        ),
        (
            format!("{valid}\n{valid}\n{main}"),
            "duplicate or reserved function",
        ),
        (
            format!(
                "{valid}\nfunction main() -> UInt8 {{
                let mutable bytes: [UInt8; 8] = [0; 8]
                let ignored = get(0, &mutable bytes)
                0
            }}"
            ),
            "host I/O effects",
        ),
        (
            format!(
                "{valid}\nfunction read_through(bytes: &mutable Slice<UInt8>) -> UnsignedWord
                effects {{ host_io }} {{ get(0, &mutable bytes[0..1]) }}
                {main}"
            ),
            "declared write effect",
        ),
        (
            format!(
                "{valid}\nfunction main() -> UInt8 effects {{ host_io }} terminates {{
                let mutable bytes: [UInt8; 8] = [0; 8]
                let ignored = get(0, &mutable bytes)
                0
            }}"
            ),
            "cannot assume host I/O completes successfully",
        ),
    ];
    for (source, expected) in cases {
        package.install_source(&source);
        let output = package.truss(&["check"]);
        assert!(!output.status.success(), "{source} unexpectedly checked");
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            error.contains(expected),
            "expected {expected:?}, received {error:?}"
        );
    }
}

#[test]
fn invalid_path_extent_and_slice_bounds_trap_before_host_calls() {
    let package = Package::new();
    for call in [
        r#"os_open(&"no terminator", 0, 0)"#,
        "os_open(&path[2..1], 0, 0)",
        "os_open(&path[0..3], 0, 0)",
    ] {
        let source = format!(
            r#"
external function os_open(path: &Slice<UInt8>, flags: UInt32, mode: UInt16) -> UInt32
    effects {{ host_io, read(path) }} = "open";
function main() -> UInt8 effects {{ host_io }} {{
    let path: [UInt8; 2] = ['a', 0]
    let ignored = {call}
    0
}}
"#
        );
        let output = package.build(&source).output().unwrap();
        assert!(!output.status.success(), "{call} should trap");
    }
}

const RUN_PROCESS: &str = r#"
external function run_process(path: &Slice<UInt8>, args: &Slice<UInt8>) -> UInt32
    effects { host_io, read(path), read(args) } = "process_run";
"#;

#[test]
fn process_run_copies_arguments_inherits_streams_and_reports_child_status() {
    let package = Package::new();
    let source = format!(
        "{RUN_PROCESS}{}",
        r#"
external function argument_count() -> UnsignedWord effects { host_io } = "process_argc";
external function copy_argument(index: UnsignedWord, bytes: &mutable Slice<UInt8>) -> UnsignedWord
    effects { host_io, write(bytes) } = "process_copy_arg";

function main() -> UInt8 effects { host_io } {
    let mutable path: [UInt8; 128] = [0; 128]
    let mutable packed: [UInt8; 8192] = [0; 8192]
    let path_len = copy_argument(1, &mutable path)
    if path_len == 0 or path_len > path.len { return 253 }
    let mutable cursor: UnsignedWord = 0
    let mutable index: UnsignedWord = 2
    let count = argument_count()
    while index < count {
        let copied = copy_argument(index, &mutable packed[cursor..packed.len])
        if copied == 0 or copied > packed.len - cursor { return 254 }
        cursor = cursor + copied
        index = index + 1
    }
    let status = run_process(&path[0..path_len], &packed[0..cursor])
    if status > 255 { return 255 }
    UInt8(status)
}
"#
    );
    package.build(&source);
    let input = package.0.join("input");
    fs::write(&input, b"stdin reached child").unwrap();
    let mut run = Command::new(package.0.join("program"));
    let output = run
        .arg("/bin/cat")
        .stdin(File::open(input).unwrap())
        .output()
        .unwrap();
    assert_success(&output);
    assert_eq!(output.stdout, b"stdin reached child");

    let output = Command::new(package.0.join("program"))
        .current_dir(&package.0)
        .env("TRUSS_TEST_VALUE", "inherited")
        .args([
            "/bin/sh",
            "-c",
            r#"printf "%s\n" "$1" "$2" "$TRUSS_TEST_VALUE"; test -f input || exit 1; exit 37"#,
            "script",
            "spaces; intact",
            "",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(37));
    assert_eq!(output.stdout, b"spaces; intact\n\ninherited\n");

    let output = Command::new(package.0.join("program"))
        .args(["/bin/sh", "-c", "kill -TERM $$"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(143));

    let output = Command::new(package.0.join("program"))
        .arg(package.0.join("does-not-exist"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(255));

    // Cross both the former 64-argument limit and a stack-probe page. The
    // child verifies every empty argument survived and returns its own status.
    for count in [65, 4097] {
        let output = Command::new(package.0.join("program"))
            .args([
                "/bin/sh",
                "-c",
                r#"expected=$1; shift; test "$#" -eq "$expected" || exit 41; for argument do test -z "$argument" || exit 42; done; exit 23"#,
                "script",
            ])
            .arg(count.to_string())
            .args(std::iter::repeat_n("", count))
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(23),
            "{count} arguments: {output:?}"
        );
    }
}

#[test]
fn process_run_rejects_unterminated_packed_arguments() {
    let package = Package::new();
    let source = format!(
        "{RUN_PROCESS}{}",
        r#"
function main() -> UInt8 effects { host_io } {
    let path: [UInt8; 9] = ['/', 'b', 'i', 'n', '/', 'c', 'a', 't', 0]
    if run_process(&path, &"unterminated") != 256 { return 1 }
    0
}
"#
    );
    let output = package.build(&source).output().unwrap();
    assert_success(&output);
    assert!(output.stdout.is_empty());
}
