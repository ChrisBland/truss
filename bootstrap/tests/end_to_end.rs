use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

const TARGET: &str = "aarch64-apple-darwin";
const CONTRACT: &str = "packages/net/frame-length/1.0.0/frame_length.truss";
const PROVIDER: &str = "packages/net/big-endian-frame-length/1.0.0/big_endian.truss";
const FIXTURE_FILES: &[&str] = &[
    "package.truss",
    "main.truss",
    "packages/net/frame-length/1.0.0/package.truss",
    CONTRACT,
    "packages/net/big-endian-frame-length/1.0.0/package.truss",
    PROVIDER,
];

static NEXT_FIXTURE: AtomicUsize = AtomicUsize::new(0);

struct Fixture {
    root: PathBuf,
}

impl Fixture {
    fn new() -> Self {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let serial = NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "truss-test-{}-{nonce}-{serial}",
            std::process::id()
        ));
        fs::create_dir(&root).unwrap();
        let fixture = Self { root };
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/frame-check");
        for file in FIXTURE_FILES {
            let dest = fixture.root.join(file);
            fs::create_dir_all(dest.parent().unwrap()).unwrap();
            fs::copy(source.join(file), dest).unwrap();
        }
        fixture
    }

    fn truss(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&self.root)
            .args(args)
            .output()
            .unwrap()
    }

    fn lock(&self) {
        assert_exit(self.truss(&["lock", "--target", TARGET]), 0);
    }

    fn check(&self) -> Output {
        self.truss(&["check", ".", "--target", TARGET])
    }

    fn replace(&self, file: &str, before: &str, after: &str) {
        let path = self.root.join(file);
        let source = fs::read_to_string(&path).unwrap();
        assert_eq!(
            source.matches(before).count(),
            1,
            "expected one occurrence in {file}"
        );
        fs::write(path, source.replacen(before, after, 1)).unwrap();
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn assert_exit(output: Output, expected: i32) {
    assert_eq!(
        output.status.code(),
        Some(expected),
        "status: {}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

fn assert_error(output: Output, expected: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "expected failure, got {}",
        output.status
    );
    assert!(
        stderr.contains(expected),
        "expected {expected:?} in stderr, got {stderr:?}"
    );
}

#[test]
fn check_requires_current_pins() {
    let fixture = Fixture::new();
    assert_error(fixture.check(), "truss lock");

    fixture.lock();
    assert_exit(fixture.check(), 0);
    fixture.replace(
        PROVIDER,
        "implementation BigEndian",
        "// New release bytes.\nimplementation BigEndian",
    );
    assert_error(fixture.check(), "pin mismatch");

    fixture.lock();
    assert_exit(fixture.check(), 0);
}

#[test]
fn rejects_false_provider_proof() {
    let fixture = Fixture::new();
    fixture.replace(PROVIDER, "<= 65535", "<= 65534");
    fixture.lock();
    assert_error(fixture.check(), "proof assertion is not established");
}

#[test]
fn rejects_unsafe_provider_read() {
    let fixture = Fixture::new();
    fixture.replace(PROVIDER, "bytes.len < 2", "bytes.len < 1");
    fixture.lock();
    assert_error(fixture.check(), "cannot prove byte index 1 is in bounds");
}

#[test]
fn rejects_provider_that_breaks_its_postcondition() {
    let fixture = Fixture::new();
    fixture.replace(PROVIDER, "Success(high * 256 + low)", "Success(0)");
    fixture.lock();
    assert_error(
        fixture.check(),
        "provider success value does not satisfy the contract",
    );
}

#[test]
fn rejects_false_client_postcondition() {
    let fixture = Fixture::new();
    fixture.replace(
        "main.truss",
        "function main() -> UInt8 {",
        "function main() -> UInt8 ensures false {",
    );
    fixture.lock();
    assert_error(
        fixture.check(),
        "postcondition is not established on every return",
    );
}

#[test]
fn accepts_deep_ordinary_expressions_and_rejects_malformed_nesting() {
    let fixture = Fixture::new();
    fs::write(
        fixture.root.join("package.truss"),
        "package \"deep-syntax\" {}\n",
    )
    .unwrap();
    fixture.lock();
    for expression in [
        format!("{}0{}", "(".repeat(2_000), ")".repeat(2_000)),
        format!("{}0", "0 + ".repeat(2_000)),
    ] {
        fs::write(
            fixture.root.join("main.truss"),
            format!("function main() -> UInt8 {{ {expression} }}\n"),
        )
        .unwrap();
        assert_exit(fixture.check(), 0);
    }
    for expression in [
        format!("{}0{}", "(".repeat(2_000), ")".repeat(1_999)),
        format!("{}0 +", "0 + ".repeat(2_000)),
        format!("value{}", ".field".repeat(2_000)) + ".",
    ] {
        fs::write(
            fixture.root.join("main.truss"),
            format!("function main() -> UInt8 {{ {expression} }}\n"),
        )
        .unwrap();
        let output = fixture.check();
        assert!(!output.status.success());
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(diagnostic.contains("expected"), "{diagnostic}");
        assert!(!diagnostic.contains("nesting exceeds"), "{diagnostic}");
    }
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn builds_and_runs_complete_and_truncated_frames() {
    let fixture = Fixture::new();
    fixture.lock();
    assert_exit(fixture.check(), 0);

    assert_exit(
        fixture.truss(&[
            "build",
            ".",
            "--target",
            TARGET,
            "--output",
            "complete-frame",
        ]),
        0,
    );
    let executable = fixture.root.join("complete-frame");
    let bytes = fs::read(&executable).unwrap();
    assert_eq!(
        bytes.get(..4),
        Some(&[0xcf, 0xfa, 0xed, 0xfe][..]),
        "expected a 64-bit Mach-O executable"
    );
    assert_exit(Command::new(executable).output().unwrap(), 0);
    assert_exit(
        fixture.truss(&["run", ".", "--", "ignored-by-frame-check"]),
        0,
    );

    fixture.replace(
        "main.truss",
        "[UInt8; 5] = [0, 3, 10, 20, 30]",
        "[UInt8; 4] = [0, 3, 10, 20]",
    );
    assert_exit(fixture.truss(&["build", ".", "-o", "short-frame"]), 0);
    assert_exit(
        Command::new(fixture.root.join("short-frame"))
            .output()
            .unwrap(),
        1,
    );
    assert_exit(fixture.truss(&["run", "."]), 1);
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn native_result_tracks_changed_contract_and_provider() {
    let fixture = Fixture::new();
    fixture.replace(
        CONTRACT,
        "256 * to_natural(bytes[0]) + to_natural(bytes[1])",
        "256 * to_natural(bytes[1]) + to_natural(bytes[0])",
    );
    fixture.replace(
        PROVIDER,
        "let high = UInt16(bytes[0])",
        "let high = UInt16(bytes[1])",
    );
    fixture.replace(
        PROVIDER,
        "let low = UInt16(bytes[1])",
        "let low = UInt16(bytes[0])",
    );
    fixture.replace(
        PROVIDER,
        "Success(high * 256 + low)",
        "Success(low + 256 * high)",
    );
    fixture.lock();

    // The original header now declares 768 bytes.
    assert_exit(fixture.truss(&["build", "-o", "little-endian-frame"]), 0);
    assert_exit(
        Command::new(fixture.root.join("little-endian-frame"))
            .output()
            .unwrap(),
        1,
    );

    // Reverse the header bytes to declare the three-byte payload.
    fixture.replace("main.truss", "[0, 3, 10, 20, 30]", "[3, 0, 10, 20, 30]");
    assert_exit(fixture.truss(&["run"]), 0);
}
