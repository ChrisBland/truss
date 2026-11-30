use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[path = "support/compiler_package.rs"]
mod compiler_package;

struct Fixture(PathBuf, Option<PathBuf>);

impl Fixture {
    fn new(manifest: &str, source: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let root = loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let root =
                std::env::temp_dir().join(format!("truss-proof-{}-{id}", std::process::id()));
            match fs::create_dir(&root) {
                Ok(()) => break root,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => panic!("{error}"),
            }
        };
        let fixture = Self(root, None);
        fixture.write("package.truss", manifest);
        fixture.write("main.truss", source);
        fixture
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn dependency(&self, name: &str, declarations: &str, source: &str) {
        let path = format!("packages/{name}/1.0.0");
        self.write(
            &format!("{path}/package.truss"),
            &format!("package \"{name}\" {{ {declarations} }}"),
        );
        self.write(&format!("{path}/module.truss"), source);
    }

    fn command(&self, action: &str) -> Output {
        self.command_with(action, &[])
    }

    fn command_with(&self, action: &str, options: &[&str]) -> Output {
        let compiler = self
            .1
            .as_deref()
            .unwrap_or_else(|| Path::new(env!("CARGO_BIN_EXE_truss")));
        let mut command = Command::new(compiler);
        if self.1.is_some() {
            command.env("PATH", "/nonexistent");
        }
        command
            .arg(action)
            .arg(&self.0)
            .args(options)
            .output()
            .unwrap()
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fn use_stage_one(&mut self) {
        let package = self.0.join("compiler");
        compiler_package::copy_to(&package);
        let executable = self.0.join("stage-one");
        for args in [
            vec!["lock"],
            vec!["build", "--output", executable.to_str().unwrap()],
        ] {
            let output = Command::new(env!("CARGO_BIN_EXE_truss"))
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
        }
        self.1 = Some(executable);
    }

    fn succeeds(&self, action: &str) {
        let output = self.command(action);
        assert!(output.status.success(), "{output:?}");
    }

    fn rejects(&self, message: &str) {
        let output = self.command("check");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && stderr.contains(message),
            "{stderr}"
        );
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn bootstrap_reports_proof_failure_codes_in_json() {
    let fixture = Fixture::new(
        "package \"diagnostics\" {}",
        "function main() -> UInt8 { 0 }",
    );
    fixture.succeeds("lock");
    let json = "--diagnostic-format=json";
    for (source, code, action, goal) in [
        (
            "function helper(value: UInt8) -> UInt8 requires value > 0 { value }\nfunction main() -> UInt8 { helper(0) }\n",
            "proof.call-precondition",
            "build",
            None,
        ),
        (
            "function main() -> UInt8 { proof { assert 0 == 1 } 0 }\n",
            "proof.assertion",
            "check",
            None,
        ),
        (
            "function main() -> UInt8 { let mutable left: UInt8 = 1; while left > 0 invariant left == 0 { left = left - 1 } left }\n",
            "proof.loop-invariant-entry",
            "check",
            Some("invariant left == 0"),
        ),
        (
            "function main() -> UInt8 { let mutable left: UInt8 = 1; while left > 0 invariant left == 1 { left = left - 1 } left }\n",
            "proof.loop-invariant-back",
            "check",
            Some("invariant left == 1"),
        ),
        (
            "function main() -> UInt8 terminates { let mutable left: UInt8 = 1; while left > 0 invariant left <= 1 decreases 1 { left = left - 1 } left }\n",
            "proof.loop-measure-not-decreasing",
            "build",
            Some("decreases 1"),
        ),
        (
            "function main() -> UInt8 { true }\n",
            "source.type-mismatch",
            "check",
            None,
        ),
        (
            "function main() -> UInt8 { missing() }\n",
            "source.elaboration",
            "check",
            None,
        ),
    ] {
        fixture.write("main.truss", source);
        let output = fixture.command_with(action, &[json]);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty());
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(
            stderr.starts_with(&format!("{{\"code\":\"{code}\",\"message\":\"")),
            "{stderr}"
        );
        let suffix = if code == "proof.call-precondition" {
            let call = "helper(0)";
            let start = source.find(call).unwrap();
            let end = start + call.len();
            let column = source.lines().nth(1).unwrap().find(call).unwrap() + 1;
            let goal = "requires value > 0";
            let requirement = source.find(goal).unwrap();
            let requirement_end = requirement + goal.len();
            let requirement_column = requirement + 1;
            format!(
                "\",\"primary\":{{\"file\":\"main.truss\",\"start\":{start},\"end\":{end},\"line\":2,\"column\":{column}}},\"related\":[{{\"file\":\"main.truss\",\"start\":{requirement},\"end\":{requirement_end},\"line\":1,\"column\":{requirement_column}}}],\"goal\":\"{goal}\",\"affine_facts\":[],\"goal_evaluation\":\"reduced-false\"}}\n"
            )
        } else if let Some(goal) = goal {
            let start = source.find(goal).unwrap();
            let end = start + goal.len();
            let column = start + 1;
            let guard = "left > 0";
            let guard_start = source.find(guard).unwrap();
            let guard_end = guard_start + guard.len();
            let guard_column = guard_start + 1;
            format!(
                "\",\"primary\":{{\"file\":\"main.truss\",\"start\":{start},\"end\":{end},\"line\":1,\"column\":{column}}},\"related\":[{{\"file\":\"main.truss\",\"start\":{guard_start},\"end\":{guard_end},\"line\":1,\"column\":{guard_column}}}],\"goal\":\"{goal}\"}}\n"
            )
        } else {
            "\",\"primary\":null,\"related\":[],\"goal\":null}\n".to_owned()
        };
        assert!(stderr.ends_with(&suffix), "{stderr}");
        assert_eq!(stderr.lines().count(), 1, "{stderr}");
    }
    assert!(
        !fixture
            .0
            .join("build/aarch64-apple-darwin/diagnostics")
            .exists()
    );

    let body = "();\n".repeat(17_000);
    fixture.write(
        "main.truss",
        &format!("function main() -> UInt8 ensures result == 0 {{ {body} 0 }}"),
    );
    let output = fixture.command_with("check", &[json]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(
        stderr.starts_with(r#"{"code":"proof.budget","message":"#),
        "{stderr}"
    );
}

#[test]
fn bootstrap_reports_the_affine_call_path_before_checking_the_requirement() {
    let fixture = Fixture::new(
        "package \"call-path\" {}",
        r#"function needs(value: UInt8) -> UInt8
    requires value >= 32 and value <= 64
{ value }

function dispatch(value: UInt8) -> UInt8 {
    if value < 16 { needs(value) } else { value }
}

function main() -> UInt8 { dispatch(1) }
"#,
    );
    fixture.succeeds("lock");
    let output = fixture.command_with("check", &["--diagnostic-format=json"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let diagnostic = String::from_utf8(output.stderr).unwrap();
    assert!(diagnostic.starts_with(r#"{"code":"proof.call-precondition","message":"source verification failed: dispatch: precondition of needs is not established"#), "{diagnostic}");
    assert!(
        diagnostic.ends_with(concat!(
            r#""goal":"requires value >= 32 and value <= 64","affine_facts":["#,
            r#"{"constant":"0","terms":[{"symbol":0,"coefficient":"1"}]},"#,
            r#"{"constant":"255","terms":[{"symbol":0,"coefficient":"-1"}]},"#,
            r#"{"constant":"15","terms":[{"symbol":0,"coefficient":"-1"}]}],"goal_evaluation":"unestablished"}"#,
            "\n"
        )),
        "{diagnostic}"
    );
}

#[test]
fn bootstrap_reports_missing_invalid_and_stale_replay_evidence() {
    let fixture = Fixture::new("package \"replay-diagnostic\" {}", RANKED);
    fixture.succeeds("lock");
    let replay = || fixture.command_with("check", &["--replay-only", "--diagnostic-format=json"]);
    let assert_code = |output: Output, code: &str| {
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(
            stderr.starts_with(&format!("{{\"code\":\"{code}\",")),
            "{stderr}"
        );
    };
    assert_code(replay(), "proof.missing-evidence");
    let receipt = "build/aarch64-apple-darwin/.proof-cache";
    fixture.write(receipt, "unrecognized receipt");
    assert_code(replay(), "proof.invalid-evidence");
    fs::write(fixture.0.join(receipt), b"TRAFP\x01\0\0\0\0\0\0").unwrap();
    assert_code(replay(), "proof.stale-evidence");
    fixture.succeeds("check");
}

#[test]
fn proves_both_branches_of_a_conditional_postcondition() {
    let source = r#"
function choose(flag: Bool) -> UInt8
    ensures if flag { result == 11 } else { result == 22 }
    terminates
{
    if flag { 11 } else { 22 }
}

function main() -> UInt8 {
    let chosen = choose(true)
    proof { assert chosen == 11 }
    0
}
"#;
    let fixture = Fixture::new("package \"conditional-proof\" {}", source);
    fixture.succeeds("lock");
    fixture.succeeds("check");

    fixture.write("main.truss", &source.replace("else { 22 }", "else { 23 }"));
    fixture.rejects("postcondition is not established");
    fixture.write(
        "main.truss",
        &source.replace(
            "if flag { result == 11 }",
            "if flag {\n    let expected = 11\n    result == expected\n}",
        ),
    );
    fixture.rejects("proof conditional branches must contain only a predicate");
}

const RANKED: &str = r#"
function count(bytes: &Slice<UInt8>) -> UnsignedWord
    effects { read(bytes) }
    ensures result == bytes.len
    terminates
{
    let mutable i: UnsignedWord = 0
    while i < bytes.len
        invariant to_natural(i) <= to_natural(bytes.len)
        decreases to_natural(bytes.len) - to_natural(i)
    {
        proof { assert i < bytes.len }
        let element = bytes[i]
        i = i + 1
    }
    proof { assert i == bytes.len }
    i
}

function main() -> UInt8 {
    let bytes = [1, 2, 3]
    if count(&bytes) == 3 { 0 } else { 1 }
}
"#;

#[test]
fn proves_loop_safety_invariant_and_decrease() {
    let fixture = Fixture::new("package \"count\" {}", RANKED);
    fixture.succeeds("lock");
    fixture.succeeds("check");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fixture.succeeds("run");

    for (before, after, message) in [
        (
            "assert i < bytes.len",
            "assert i == bytes.len",
            "proof assertion is not established",
        ),
        (
            "invariant to_natural(i) <=",
            "invariant to_natural(i) <",
            "loop invariant is not established at entry",
        ),
        (
            "decreases to_natural(bytes.len) - to_natural(i)",
            "decreases to_natural(i)",
            "loop decreases measure does not strictly decrease",
        ),
        (
            "bytes[i]",
            "bytes[i + 1]",
            "cannot prove read index is in bounds",
        ),
    ] {
        fixture.write("main.truss", &RANKED.replace(before, after));
        fixture.rejects(message);
    }
}

#[test]
fn verifies_termination_claims_across_calls() {
    let fixture = Fixture::new(
        "package \"recursive\" {}",
        "function a() -> UInt8 terminates { b() }
         function b() -> UInt8 terminates { a() }
         function main() -> UInt8 { a() }",
    );
    fixture.succeeds("lock");
    fixture.rejects("recursive termination claims");
}

#[test]
fn bootstrap_reuses_proof_work_across_private_provider_edits() {
    const PROVIDER: &str = r#"implementation NativeDouble of Double {
        function twice(value: UInt8) -> UInt8 { value + value }
    }"#;
    let manifest = |contract, provider| {
        format!(
            r#"package "incremental" {{
                requires Double from "lib/double" version "{contract}"
                bind Double to provider "impl/double" version "{provider}"
            }}"#
        )
    };
    let contract = |limit| {
        format!(
            r#"contract Double {{
                function twice(value: UInt8) -> UInt8
                    requires value <= {limit}
                    ensures to_natural(result) == 2 * to_natural(value)
                    terminates
            }}"#
        )
    };
    let fixture = Fixture::new(
        &manifest("1.0.0", "1.0.0"),
        r#"function caller(value: UInt8) -> UInt8 imports D = Double
            requires value <= 100
            ensures to_natural(result) == 2 * to_natural(value)
            terminates
        { D.twice(value) }
        function main() -> UInt8 { caller(21) }"#,
    );
    fixture.dependency("lib/double", "", &contract(127));
    fixture.dependency("impl/double", "", PROVIDER);
    fixture.succeeds("lock");

    let build = fixture.0.join("build/aarch64-apple-darwin");
    let work = build.join(".proof-work");
    let counts = |action, provider| {
        let output = fixture.command_with(action, &["--proof-work-stats"]);
        assert!(
            output.status.success() && output.stdout.is_empty(),
            "{output:?}"
        );
        let stats = String::from_utf8(output.stderr).unwrap();
        let mut lines = stats.lines();
        let row = |line: Option<&str>, prefix: &str| {
            let (replayed, searched) = line
                .and_then(|line| line.strip_prefix(prefix))
                .and_then(|text| text.split_once(" searched="))
                .unwrap_or_else(|| panic!("{stats}"));
            (
                replayed.parse::<usize>().unwrap(),
                searched.parse::<usize>().unwrap(),
            )
        };
        let caller = row(lines.next(), "proof-work caller replayed=");
        let provider = row(
            lines.next(),
            &format!("proof-work provider impl/double@{provider}:Double replayed="),
        );
        assert!(lines.next().is_none(), "{stats}");
        (caller, provider)
    };

    let cold = counts("check", "1.0.0");
    let ((caller_replays, caller_searches), (provider_replays, provider_searches)) = cold;
    assert_eq!((caller_replays, provider_replays), (0, 0));
    assert!(caller_searches > 0 && provider_searches > 0);
    let initial = fs::read(&work).unwrap();
    let warm = counts("check", "1.0.0");
    let ((caller_replays, warm_caller_searches), (provider_replays, warm_provider_searches)) = warm;
    assert!(caller_replays > 0 && provider_replays > 0);
    assert!(warm_caller_searches < caller_searches && warm_provider_searches < provider_searches);
    assert_eq!(fs::read(&work).unwrap(), initial);

    let caller_source = fs::read_to_string(fixture.0.join("main.truss")).unwrap();
    fixture.write(
        "main.truss",
        &caller_source.replace("caller(21)", "caller(22)"),
    );
    let ((edited_replays, edited_searches), provider) = counts("check", "1.0.0");
    assert!(edited_replays > 0 && edited_searches < caller_searches);
    assert_eq!(provider, warm.1);
    fixture.write("main.truss", &caller_source);

    fs::write(&work, &initial[..initial.len() - 1]).unwrap();
    assert_eq!(counts("check", "1.0.0"), cold);
    assert_eq!(fs::read(&work).unwrap(), initial);

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        assert_eq!(counts("build", "1.0.0"), warm);
        let executable = build.join("incremental");
        let native = fs::read(&executable).unwrap();
        let receipt = build.join(".proof-cache");
        let warm_receipt = fs::read(&receipt).unwrap();
        fs::remove_file(&work).unwrap();
        assert_eq!(counts("build", "1.0.0"), cold);
        assert_eq!(fs::read(&executable).unwrap(), native);
        assert_eq!(fs::read(&receipt).unwrap(), warm_receipt);
        assert_eq!(Command::new(executable).status().unwrap().code(), Some(42));
        let strict = fixture.command_with("check", &["--replay-only"]);
        assert!(strict.status.success(), "{strict:?}");
    }

    fixture.write(
        "packages/impl/double/1.0.1/package.truss",
        r#"package "impl/double" {}"#,
    );
    fixture.write(
        "packages/impl/double/1.0.1/module.truss",
        &PROVIDER.replace(
            "value + value",
            "if value == 0 { 0 } else { value + value }",
        ),
    );
    fixture.write("package.truss", &manifest("1.0.0", "1.0.1"));
    fixture.succeeds("lock");
    let (caller, (replayed, searched)) = counts("check", "1.0.1");
    assert_eq!(caller, warm.0);
    assert_eq!(replayed, 0);
    assert!(searched > 0);

    for (version, limit) in [("1.0.1", 110), ("1.0.2", 90)] {
        fixture.write(
            &format!("packages/lib/double/{version}/package.truss"),
            r#"package "lib/double" {}"#,
        );
        fixture.write(
            &format!("packages/lib/double/{version}/module.truss"),
            &contract(limit),
        );
    }
    fixture.write("package.truss", &manifest("1.0.1", "1.0.1"));
    fixture.succeeds("lock");
    let ((caller_replays, caller_searches), (provider_replays, provider_searches)) =
        counts("check", "1.0.1");
    assert_eq!((caller_replays, provider_replays), (0, 0));
    assert!(caller_searches > 0 && provider_searches > 0);

    let last_success = fs::read(&work).unwrap();
    fixture.write("package.truss", &manifest("1.0.2", "1.0.1"));
    fixture.succeeds("lock");
    let rejected = fixture.command_with("check", &["--diagnostic-format=json"]);
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("proof.call-precondition"));
    assert_eq!(fs::read(&work).unwrap(), last_success);
    fs::remove_file(work).unwrap();
    let cold_rejected = fixture.command_with("check", &["--diagnostic-format=json"]);
    assert_eq!(rejected.stderr, cold_rejected.stderr);
}

#[test]
fn checks_and_links_scoped_provider_contracts() {
    const ROOT_MANIFEST: &str = r#"package "app" {
        requires Double from "lib/double" version "1.0.0"
        bind Double to provider "impl/double" version "1.0.0"
    }"#;
    const CLIENT: &str = r#"
        function main() -> UInt8 imports D = Double {
            let value = D.twice(21)
            proof { assert value == 42 }
            if value == 42 { 0 } else { 1 }
        }
    "#;
    let fixture = Fixture::new(ROOT_MANIFEST, CLIENT);
    fixture.dependency(
        "lib/double",
        "",
        r#"contract Double {
            function twice(number: UInt8) -> UInt8
                requires number <= 127
                ensures to_natural(result) == 2 * to_natural(number)
                terminates
        }"#,
    );
    fixture.dependency(
        "impl/double",
        r#"requires Add from "lib/add" version "1.0.0"
           bind Add to provider "impl/add" version "1.0.0""#,
        r#"implementation ViaAdd of Double {
            function twice(n: UInt8) -> UInt8 imports A = Add { A.sum(n, n) }
        }"#,
    );
    fixture.dependency(
        "lib/add",
        "",
        r#"contract Add {
            function sum(a: UInt8, b: UInt8) -> UInt8
                requires to_natural(a) + to_natural(b) <= 255
                ensures to_natural(result) == to_natural(a) + to_natural(b)
                terminates
        }"#,
    );
    fixture.dependency(
        "impl/add",
        "",
        "implementation NativeAdd of Add { function sum(x: UInt8, y: UInt8) -> UInt8 { x + y } }",
    );
    fixture.succeeds("lock");
    fixture.succeeds("check");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fixture.succeeds("run");

    fixture.write("main.truss", &CLIENT.replace("twice(21)", "twice(128)"));
    fixture.rejects("precondition of twice is not established");
    fixture.write("main.truss", CLIENT);
    fixture.write(
        "packages/impl/add/1.0.0/module.truss",
        "implementation NativeAdd of Add { function sum(x: UInt8, y: UInt8) -> UInt8 { x } }",
    );
    fixture.rejects("pin mismatch");
    fixture.succeeds("lock");
    fixture.rejects("postcondition is not established");
}

const QUEUE_CONTRACT: &str = include_str!("fixtures/queue-contract.truss");

const QUEUE_PROVIDER: &str = include_str!("fixtures/ring-provider.truss");

const QUEUE_CLIENT: &str = include_str!("fixtures/queue-client.truss");

#[test]
fn opaque_provider_swap_rebuilds_layout_and_preserves_client_source_and_proof() {
    let fixture = queue_swap_fixture();
    exercise_queue_swap(
        &fixture,
        "pin mismatch",
        "opaque representation fields are private",
        "may be uninitialized",
        "while its storage is captured",
    );
}

#[test]
fn opaque_provider_layout_does_not_change_portable_caller_evidence() {
    let fixture = queue_swap_fixture();
    let publish = |name: &str| {
        fixture.succeeds("lock");
        let output = fixture.0.join(name);
        let published = Command::new(env!("CARGO_BIN_EXE_truss"))
            .arg("prove-caller")
            .arg(&fixture.0)
            .arg("-o")
            .arg(&output)
            .output()
            .unwrap();
        assert!(published.status.success(), "{published:?}");
        fs::read(output).unwrap()
    };
    let ring = publish("ring.proof");
    fixture.write("package.truss", &queue_manifest("bob/padded"));
    let padded = publish("padded.proof");
    assert_eq!(ring, padded);
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn self_hosted_compiler_preserves_client_proof_through_an_opaque_provider_swap() {
    let mut fixture = queue_swap_fixture();
    fixture.use_stage_one();
    exercise_queue_swap(
        &fixture,
        "stale package.lock",
        "private representation",
        "may be uninitialized",
        "conflicting borrow",
    );
}

fn queue_manifest(provider: &str) -> String {
    format!(
        r#"package "queue-app" {{
            requires ByteQueue from "net/byte-queue" version "1.0.0"
            bind ByteQueue to provider "{provider}" version "1.0.0"
        }}"#
    )
}

fn queue_swap_fixture() -> Fixture {
    let fixture = Fixture::new(&queue_manifest("alice/ring"), QUEUE_CLIENT);
    fixture.dependency("net/byte-queue", "", QUEUE_CONTRACT);
    fixture.dependency("alice/ring", "", QUEUE_PROVIDER);
    let padded = QUEUE_PROVIDER
        .replace("implementation Ring", "implementation Padded")
        .replace(
            "head: UnsignedWord, length: UnsignedWord, slots: [UInt8; 4]",
            "slots: [UInt8; 4], padding: [UInt8; 8], length: UnsignedWord, head: UnsignedWord",
        )
        .replace("slots: [0; 4] }", "slots: [0; 4], padding: [0; 8] }");
    fixture.dependency("bob/padded", "", &padded);
    fixture
}

fn exercise_queue_swap(fixture: &Fixture, stale: &str, private: &str, moved: &str, borrowed: &str) {
    fixture.succeeds("lock");
    fixture.succeeds("check");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fixture.succeeds("run");

    fixture.write("package.truss", &queue_manifest("bob/padded"));
    fixture.rejects(stale);
    fixture.succeeds("lock");
    fixture.succeeds("check");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fixture.succeeds("run");

    fixture.write(
        "main.truss",
        &QUEUE_CLIENT.replace("let capacity", "let private = queue.head\n    let capacity"),
    );
    fixture.rejects(private);
    fixture.write(
        "main.truss",
        &QUEUE_CLIENT.replace("let capacity", "let moved = queue\n    let capacity"),
    );
    fixture.rejects(moved);
    fixture.write(
        "main.truss",
        &QUEUE_CLIENT.replace(
            "let capacity",
            "let invalid = Q.compare(&queue, queue)\n    let capacity",
        ),
    );
    fixture.rejects(borrowed);
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn cached_evidence_is_replayed_and_cannot_authorize_a_changed_proof() {
    let fixture = Fixture::new("package \"count\" {}", RANKED);
    fixture.succeeds("lock");
    fixture.succeeds("build");
    let directory = fixture.0.join("build/aarch64-apple-darwin");
    let executable = directory.join("count");
    let cache = directory.join(".proof-cache");
    let first = fs::read(&executable).unwrap();
    let certificates = fs::read(&cache).unwrap();
    assert!(
        certificates.len() > 12,
        "the build must cache nontrivial derivations"
    );

    let consumer = Fixture::new("package \"count\" {}", RANKED);
    consumer.succeeds("lock");
    let replay = || {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .arg("check")
            .arg(&consumer.0)
            .arg("--replay-only")
            .output()
            .unwrap()
    };
    assert!(!replay().status.success());
    fs::create_dir_all(consumer.0.join("build/aarch64-apple-darwin")).unwrap();
    fs::copy(
        &cache,
        consumer.0.join("build/aarch64-apple-darwin/.proof-cache"),
    )
    .unwrap();
    let checked = replay();
    assert!(checked.status.success(), "{checked:?}");

    fixture.succeeds("build");
    assert_eq!(fs::read(&executable).unwrap(), first);
    assert_eq!(fs::read(&cache).unwrap(), certificates);

    fs::write(&cache, b"corrupt local cache").unwrap();
    fixture.succeeds("build");
    assert_eq!(fs::read(&executable).unwrap(), first);
    assert_eq!(fs::read(&cache).unwrap(), certificates);

    fixture.write(
        "main.truss",
        &RANKED.replace("assert i < bytes.len", "assert i == bytes.len"),
    );
    fixture.rejects("proof assertion is not established");
}

#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn independently_validates_all_native_operations_of_a_provider() {
    let fixture = Fixture::new(
        r#"package "guarded" {
            requires Guarded from "ops/guarded" version "1.0.0"
            bind Guarded to provider "impl/guarded" version "1.0.0"
        }"#,
        r#"function main() -> UInt8 imports G = Guarded {
            let first = G.advance(254)
            let second = G.advance(255)
            proof { assert first == 255 and second == 255 }
            if first == 255 and second == 255 { 0 } else { 1 }
        }"#,
    );
    fixture.dependency(
        "ops/guarded",
        "",
        r#"contract Guarded {
            function advance(byte: UInt8) -> UInt8
                ensures (byte < 255 and result == byte + 1) or (byte == 255 and result == 255)
                terminates
        }"#,
    );
    fixture.dependency(
        "impl/guarded",
        "",
        r#"implementation Bounded of Guarded {
            function advance(value: UInt8) -> UInt8 {
                if value < 255 { value + 1 } else { 255 }
            }
        }"#,
    );
    fixture.succeeds("lock");
    fixture.succeeds("build");
    let executable = fixture.0.join("build/aarch64-apple-darwin/guarded");
    let bytes = fs::read(&executable).unwrap();
    let marker = b"TRUSS\0\0\x03";
    let offset = bytes
        .windows(marker.len())
        .position(|window| window == marker)
        .unwrap();
    let verified = offset + marker.len() + 4 * 32;
    assert_eq!(&bytes[verified..verified + 8], &[1, 0, 0, 0, 0, 0, 0, 0]);
    assert!(Command::new(executable).status().unwrap().success());
}

#[test]
fn preserves_byte_storage_on_failure_across_calls() {
    let source = r#"
function attempt(bytes: &mutable Slice<UInt8>, commit: Bool) -> Bool
    effects { write(bytes) }
    ensures result or unchanged(bytes)
    terminates
{
    if bytes.len == 0 { return false }
    if commit == false { return false }
    bytes[0] = 19
    true
}

function forward(bytes: &mutable Slice<UInt8>, commit: Bool) -> Bool
    effects { write(bytes) }
    ensures result or unchanged(bytes)
    terminates
{
    let ok = attempt(bytes, commit)
    if ok == false { proof { assert unchanged(bytes) } }
    ok
}

function main() -> UInt8 { 0 }
"#;
    let fixture = Fixture::new("package \"frame-proof\" {}", source);
    fixture.succeeds("lock");
    fixture.succeeds("check");

    let writes_on_failure = source.replace(
        "    if commit == false { return false }\n    bytes[0] = 19",
        "    bytes[0] = 19\n    if commit == false { return false }",
    );
    fixture.write("main.truss", &writes_on_failure);
    fixture.rejects("postcondition is not established");

    let unknown_write = r#"
function may_write(bytes: &mutable Slice<UInt8>) -> ()
    effects { write(bytes) } terminates
{}

function cannot_infer_write(bytes: &mutable Slice<UInt8>) -> ()
    effects { write(bytes) }
    ensures unchanged(bytes) == false
    terminates
{
    may_write(bytes)
}

function main() -> UInt8 { 0 }
"#;
    fixture.write("main.truss", unknown_write);
    fixture.rejects("postcondition is not established");

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        let mut fixture = fixture;
        fixture.use_stage_one();
        fixture.write("main.truss", source);
        fixture.succeeds("lock");
        fixture.succeeds("check");
        fixture.write("main.truss", &writes_on_failure);
        fixture.rejects("ensures result or unchanged(bytes)");
        fixture.write("main.truss", unknown_write);
        fixture.rejects("ensures unchanged(bytes) == false");
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn bootstrap_batch_reuses_modules_and_rechecks_changed_locked_inputs() {
    const PROVIDER_FILE: &str = "packages/example/inline-step/1.0.0/module.truss";
    let fixture = |body: &str, guarantee: &str| {
        let package = Fixture::new(
            r#"package "module-reuse" {
    requires Step from "example/step" version "1.0.0"
    bind Step to provider "example/inline-step" version "1.0.0"
}"#,
            "function main() -> UInt8 imports S = Step { S.advance(7) }\n",
        );
        package.dependency(
            "example/step",
            "",
            &format!(
                "contract Step {{ function advance(value: UInt8) -> UInt8\n    requires value < 255\n    ensures {guarantee}\n    terminates\n}}\n",
            ),
        );
        package.dependency(
            "example/inline-step",
            "",
            &format!(
                "implementation Inline of Step {{ function advance(value: UInt8) -> UInt8 {{ {body} }} }}\n",
            ),
        );
        package.succeeds("lock");
        package
    };
    let base = fixture("value", "result >= value");
    let provider_edit = fixture("value + 1", "result >= value");
    let public_edit = fixture("value + 1", "result >= value and result <= value + 1");

    let batch = |action: &str, options: &[&str], packages: &[&Fixture]| {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .env("PATH", "/nonexistent")
            .args(["batch", action])
            .args(options)
            .args(packages.iter().map(|package| &package.0))
            .output()
            .unwrap()
    };
    let build = "build/aarch64-apple-darwin";
    let artifact = |package: &Fixture, name| fs::read(package.0.join(build).join(name)).unwrap();

    let statistics = ["--package-work-stats"];
    let another_consumer = fixture("value", "result >= value");
    another_consumer.write(
        "package.truss",
        r#"package "other-consumer" {
    requires Step from "example/step" version "1.0.0"
    bind Step to provider "example/inline-step" version "1.0.0"
    requires Other from "example/other" version "1.0.0"
    bind Other to provider "example/inline-other" version "1.0.0"
}
"#,
    );
    another_consumer.dependency(
        "example/other",
        "",
        "contract Other { function constant() -> UInt8 ensures result == 5 terminates }",
    );
    another_consumer.dependency(
        "example/inline-other",
        "",
        "implementation Inline of Other { function constant() -> UInt8 { 5 } }",
    );
    another_consumer.write(
        "main.truss",
        "function earlier() -> UInt8 ensures result == 6 { 6 }\nfunction main() -> UInt8 imports S = Step { S.advance(earlier()) }\n",
    );
    another_consumer.succeeds("lock");
    assert!(
        fs::read(base.0.join("package.lock"))
            .unwrap()
            .starts_with(b"truss-bootstrap-lock-v2\n")
    );
    assert!(
        fs::read(another_consumer.0.join("package.lock"))
            .unwrap()
            .starts_with(b"truss-bootstrap-lock-v2\n")
    );
    let consumers = [&base, &another_consumer, &provider_edit, &public_edit];
    let checked = batch("check", &statistics, &consumers);
    assert!(checked.status.success(), "{checked:?}");
    let messages = String::from_utf8(checked.stderr).unwrap();
    let checked_provider_lines: Vec<_> = messages
        .lines()
        .filter(|line| line.starts_with("provider-work "))
        .collect();
    let expected = [0, 1, 0, 0]
        .into_iter()
        .zip(consumers)
        .map(|(count, package)| format!("provider-work reused={count} {}", package.0.display()))
        .collect::<Vec<_>>();
    assert_eq!(checked_provider_lines, expected);

    let packages = [&base, &base, &provider_edit, &public_edit];
    let output = batch("build", &statistics, &packages);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty());
    let messages = String::from_utf8(output.stderr).unwrap();
    let expected = [
        ("package-work parsed=3 reused=0", &base),
        ("package-work parsed=0 reused=3", &base),
        ("package-work parsed=1 reused=2", &provider_edit),
        ("package-work parsed=3 reused=0", &public_edit),
    ];
    let expected = expected.map(|(counts, package)| format!("{counts} {}", package.0.display()));
    assert_eq!(messages.lines().collect::<Vec<_>>(), expected);
    assert_ne!(
        artifact(&base, "module-reuse"),
        artifact(&provider_edit, "module-reuse")
    );

    for package in [&base, &provider_edit, &public_edit] {
        let warm = artifact(package, "module-reuse");
        let receipt = artifact(package, ".proof-cache");
        fs::remove_dir_all(package.0.join("build")).unwrap();
        package.succeeds("build");
        assert_eq!(warm, artifact(package, "module-reuse"));
        assert_eq!(receipt, artifact(package, ".proof-cache"));
    }
    let strict = batch("check", &["--replay-only"], &packages);
    assert!(strict.status.success(), "{strict:?}");

    let invalid = fixture("0", "result >= value");
    let unvisited = fixture("value", "result >= value");
    let diagnostic = ["--diagnostic-format=json"];
    let interrupted = batch("build", &diagnostic, &[&base, &invalid, &unvisited]);
    let cold = invalid.command_with("build", &diagnostic);
    assert!(!interrupted.status.success());
    assert_eq!(interrupted.stderr, cold.stderr);
    assert!(String::from_utf8_lossy(&cold.stderr).contains("\"code\":\"proof.postcondition\""));
    assert!(!invalid.0.join(build).exists() && !unvisited.0.join(build).exists());
    let warm_failure = batch("check", &diagnostic, &[&base, &invalid]);
    let cold_failure = invalid.command_with("check", &diagnostic);
    assert!(!warm_failure.status.success() && !cold_failure.status.success());
    assert_eq!(warm_failure.stderr, cold_failure.stderr);

    let invalid_caller = fixture("value", "result >= value");
    invalid_caller.write(
        "main.truss",
        "function main() -> UInt8 imports S = Step { S.advance(255) }\n",
    );
    let warm_failure = batch("check", &diagnostic, &[&base, &invalid_caller]);
    let cold_failure = invalid_caller.command_with("check", &diagnostic);
    assert!(!warm_failure.status.success() && !cold_failure.status.success());
    assert_eq!(warm_failure.stderr, cold_failure.stderr);
    assert!(String::from_utf8_lossy(&cold_failure.stderr).contains("proof.call-precondition"));

    unvisited.succeeds("build");
    assert_eq!(
        artifact(&base, "module-reuse"),
        artifact(&unvisited, "module-reuse")
    );

    let prior = artifact(&unvisited, "module-reuse");
    unvisited.write(PROVIDER_FILE, "invalid replacement without a new lock\n");
    let stale = batch("build", &diagnostic, &[&base, &unvisited]);
    let cold = unvisited.command_with("build", &diagnostic);
    assert!(!stale.status.success());
    assert_eq!(stale.stderr, cold.stderr);
    assert!(String::from_utf8_lossy(&cold.stderr).contains("pin mismatch"));
    assert_eq!(prior, artifact(&unvisited, "module-reuse"));
}

#[test]
fn bootstrap_batch_shares_checked_caller_certificates_between_packages() {
    let helper = "function advance(value: UInt8) -> UInt8
        requires value < 255
        ensures result > value
        terminates
    { value + 1 }";
    let package = |name, helper, expression| {
        let fixture = Fixture::new(
            &format!("package \"{name}\" {{}}"),
            &format!("{helper}\nfunction main() -> UInt8 {{ {expression} }}"),
        );
        fixture.succeeds("lock");
        fixture
    };
    let first = package("first-caller", helper, "advance(40)");
    let second = package("second-caller", helper, "advance(41)");
    let rejected = package(
        "rejected-caller",
        &helper.replace("value + 1", "value"),
        "advance(42)",
    );
    let command = |action, cases: &[&Fixture], flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .args(["batch", action])
            .args(flags)
            .args(cases.iter().map(|case| &case.0))
            .output()
            .unwrap()
    };
    let uses_native = cfg!(all(target_os = "macos", target_arch = "aarch64"));
    let action = if uses_native { "build" } else { "check" };
    let checked = command(action, &[&first, &second], &["--package-work-stats"]);
    assert!(checked.status.success(), "{checked:?}");
    let messages = String::from_utf8(checked.stderr).unwrap();
    let replays: Vec<_> = messages
        .lines()
        .filter_map(|line| line.strip_prefix("session-proof replayed="))
        .map(|suffix| suffix.split_once(' ').unwrap())
        .collect();
    assert_eq!(replays.len(), 1, "{messages}");
    assert!(replays[0].0.parse::<usize>().unwrap() > 0, "{messages}");
    assert_eq!(Path::new(replays[0].1), second.0);
    if uses_native {
        let replayed = second.command_with("check", &["--replay-only"]);
        assert!(replayed.status.success(), "{replayed:?}");
        let image = second.0.join("build/aarch64-apple-darwin/second-caller");
        assert_eq!(Command::new(image).status().unwrap().code(), Some(42));
    }

    let flags = ["--diagnostic-format=json"];
    let warm = command("check", &[&first, &rejected], &flags);
    let cold = rejected.command_with("check", &flags);
    assert!(!warm.status.success() && !cold.status.success());
    assert_eq!(warm.stderr, cold.stderr);
    assert!(String::from_utf8_lossy(&warm.stderr).contains("proof.postcondition"));
}
