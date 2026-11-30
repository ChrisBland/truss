use super::*;

const MANIFEST: &str = include_str!("../fixtures/branch-retry/package.truss");
const SOURCE: &str = include_str!("../fixtures/branch-retry/main.truss");

#[test]
fn both_compilers_retry_independent_branches_and_preserve_modulo_choices() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let original = "proof { assert byte < 64 }";
    assert_eq!(SOURCE.matches(original).count(), 1);
    let sibling_claim = SOURCE.replace(original, "proof { assert byte >= 64 }");

    for (stage, compiler) in [
        ("bootstrap", bootstrap),
        ("self-hosted", self_hosted.as_path()),
    ] {
        let package = fixture.0.join(stage);
        fs::create_dir(&package).unwrap();
        fs::write(package.join("package.truss"), MANIFEST).unwrap();
        let entry = package.join("main.truss");
        fs::write(&entry, SOURCE).unwrap();

        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };

        succeed(run(&["lock"]));
        succeed(run(&["check"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/branch-retry"),
        )));

        fs::write(&entry, &sibling_claim).unwrap();
        let rejected = run(&["check", "--diagnostic-format=json"]);
        assert_rejected(&rejected, &["proof.assertion"]);
        let replayed = run(&["check", "--replay-only", "--diagnostic-format=json"]);
        assert_rejected(&replayed, &["proof.assertion", "proof.stale-evidence"]);
    }
}

#[test]
fn self_hosted_traversal_hints_preserve_strict_replay_and_native_output() {
    use truss::digest::sha256;

    const HEADER: usize = 112;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("traversal-hints");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "traversal-hints" {}"#,
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        include_str!("../fixtures/compositional-fill.truss"),
    )
    .unwrap();
    let run = |args: &[&str]| {
        bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    let replay = ["check", "--replay-only", "--diagnostic-format=json"];
    succeed(run(&["lock"]));
    succeed(run(&["build"]));
    let build = package.join("build/aarch64-apple-darwin");
    let receipt = build.join(".proof-cache");
    let retained = fs::read(&receipt).unwrap();
    let stamp = build.join(".proof-snapshot");
    let snapshot = fs::read(&stamp).unwrap();
    let sidecar = build.join(".proof-traversal");
    let hint = fs::read(&sidecar).unwrap();
    assert_eq!(&hint[..8], b"TRUSST01");
    assert_eq!(&hint[8..104], &snapshot[8..104]);
    assert_eq!(hint.len(), HEADER + 4);
    succeed(run(&replay));
    assert_eq!(fs::read(&sidecar).unwrap(), hint);

    fs::remove_file(&sidecar).unwrap();
    succeed(run(&replay));
    assert!(!sidecar.exists());
    succeed(run(&["build", "--replay-only", "-o", "without-hint"]));

    for offset in [0, 8, 40, 72, 104, HEADER] {
        let mut altered = hint.clone();
        altered[offset] = 255;
        fs::write(&sidecar, altered).unwrap();
        succeed(run(&replay));
    }
    fs::write(&sidecar, &hint[..hint.len() - 1]).unwrap();
    succeed(run(&replay));

    let mut alternate = hint;
    alternate[HEADER..].fill(5);
    fs::write(&sidecar, &alternate).unwrap();
    succeed(run(&replay));
    succeed(run(&["build", "--replay-only", "-o", "with-hint"]));
    assert_eq!(
        fs::read(package.join("without-hint")).unwrap(),
        fs::read(package.join("with-hint")).unwrap(),
    );
    assert_eq!(fs::read(&receipt).unwrap(), retained);
    assert_eq!(fs::read(&stamp).unwrap(), snapshot);

    let empty = b"TRAFP\x01\0\0\0\0\0\0";
    fs::write(&receipt, empty).unwrap();
    alternate[72..104].copy_from_slice(sha256(empty).as_bytes());
    fs::write(&sidecar, &alternate).unwrap();
    assert_rejected(
        &run(&replay),
        &["proof.stale-evidence", "proof.unestablished"],
    );
}

#[test]
fn both_compilers_check_proofs_with_many_natural_binders() {
    const TRAVERSAL_HEADER: usize = 112;
    const COMPACT_WIDTH: u8 = 6;
    const REDUCED_PREMISES: u8 = 8;
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let mut source = String::from(
        r#"function chain(a: UInt64, b: UInt64, c: UInt64, d: UInt64,
    e: UInt64, f: UInt64, g: UInt64, h: UInt64) -> UInt64
    requires a <= b and b <= c and c <= d and d <= e and e <= f and f <= g and g < h
    ensures a < result
{
    proof {
"#,
    );
    append_natural_proofs(&mut source);
    source.push_str(
        r#"        assert a < h
    }
    h
}

function main() -> UInt8 {
    if chain(0, 1, 2, 3, 4, 5, 6, 7) == 7 { 0 } else { 1 }
}
"#,
    );
    let false_claim = source.replace("assert a < h", "assert h < a");

    for (stage, compiler) in [
        ("bootstrap", bootstrap),
        ("self-hosted", self_hosted.as_path()),
    ] {
        let package = fixture.0.join(stage);
        fs::create_dir(&package).unwrap();
        fs::write(
            package.join("package.truss"),
            r#"package "compact-natural-bounds" {}"#,
        )
        .unwrap();
        let entry = package.join("main.truss");
        fs::write(&entry, &source).unwrap();
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };

        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        let build = package.join("build/aarch64-apple-darwin");
        succeed(bounded_output(&mut Command::new(
            build.join("compact-natural-bounds"),
        )));

        if stage == "self-hosted" {
            let sidecar = build.join(".proof-traversal");
            let hint = fs::read(&sidecar).unwrap();
            assert_eq!(&hint[TRAVERSAL_HEADER..], &[COMPACT_WIDTH, 0]);
            fs::remove_file(&sidecar).unwrap();
            succeed(run(&["check", "--replay-only"]));
            assert!(!sidecar.exists());
        }

        fs::write(&entry, &false_claim).unwrap();
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["proof.assertion"],
        );

        // Distinct affine rows leave room for the natural lower bounds but
        // exceed the premise budget when every machine upper bound is added.
        let mut extra = String::new();
        for coefficient in 1..=116 {
            use std::fmt::Write;
            writeln!(
                extra,
                "        assert 0 <= to_natural(a) + {coefficient} * to_natural(b)"
            )
            .unwrap();
        }
        extra.push_str("        assert a < h");
        let pressure = source.replace("        assert a < h", &extra);
        fs::write(&entry, &pressure).unwrap();
        succeed(run(&["build"]));
        if stage == "self-hosted" {
            let sidecar = build.join(".proof-traversal");
            let hint = fs::read(&sidecar).unwrap();
            assert_eq!(&hint[TRAVERSAL_HEADER..], &[REDUCED_PREMISES, 0]);
            succeed(run(&["check", "--replay-only"]));
            fs::remove_file(sidecar).unwrap();
        }
        succeed(run(&["build", "--replay-only", "-o", "replayed"]));
        succeed(bounded_output(&mut Command::new(package.join("replayed"))));
        fs::write(&entry, pressure.replace("assert a < h", "assert a != a")).unwrap();
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["proof.assertion", "assert a != a"],
        );
    }
}

#[test]
fn self_hosted_replays_with_dominated_affine_premises() {
    use std::fmt::Write;

    const TRAVERSAL_HEADER: usize = 112;
    const ADMITTED_ROWS: u8 = 7;
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("dominated-affine-premises");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "dominated-affine-premises" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let mut source = String::from(
        r#"function chain(a: UInt64, b: UInt64, c: UInt64, d: UInt64,
    e: UInt64, f: UInt64, h: UInt64, data: &Slice<UInt8>) -> UInt64 effects { read(data) }
    requires data.len == 1
    requires a <= 10
    requires a <= b and b <= c and c <= d and d <= e and e <= f and f < h
    ensures a < result
{
    proof {
"#,
    );
    append_natural_proofs(&mut source);
    for weaker in 11..=132 {
        writeln!(source, "        assert a <= {weaker}").unwrap();
    }
    source.push_str(
        r#"        assert a < h
    }
    let observed = observe(data)
    proof { assert forall(i, data.len, snapshot(data)[i] == observed) }
    h
}

function observe(data: &Slice<UInt8>) -> UInt8 effects { read(data) }
    requires data.len == 1
    ensures forall(i, data.len, snapshot(data)[i] == result)
{
    data[0]
}

function main() -> UInt8 {
    if chain(0, 1, 2, 3, 4, 5, 7, &"x") == 7 { 0 } else { 1 }
}
"#,
    );
    fs::write(&entry, &source).unwrap();
    let run = |args: &[&str]| {
        bounded_output(
            Command::new(&compiler)
                .current_dir(&package)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    succeed(run(&["lock"]));
    succeed(run(&["build"]));
    let build = package.join("build/aarch64-apple-darwin");
    let sidecar = build.join(".proof-traversal");
    let mut hint = fs::read(&sidecar).unwrap();
    assert_eq!(&hint[TRAVERSAL_HEADER..], &[ADMITTED_ROWS, 0, 0]);
    succeed(run(&["check", "--replay-only"]));
    hint[72] ^= 1;
    fs::write(&sidecar, hint).unwrap();
    succeed(run(&["check", "--replay-only"]));
    fs::remove_file(sidecar).unwrap();
    succeed(run(&["build", "--replay-only", "-o", "replayed"]));
    let native = build.join("dominated-affine-premises");
    let replayed = package.join("replayed");
    assert_eq!(fs::read(native).unwrap(), fs::read(&replayed).unwrap());
    succeed(bounded_output(&mut Command::new(replayed)));

    // The preceding proof still needs the admitted-rows retry. Its failed
    // call must render a diagnostic using the single-row affine buffer.
    let observe_requirement = "    requires data.len == 1\n    ensures forall";
    assert_eq!(source.matches(observe_requirement).count(), 1);
    fs::write(
        &entry,
        source.replace(
            observe_requirement,
            "    requires data.len == 2\n    ensures forall",
        ),
    )
    .unwrap();
    let rejected_call = run(&["check", "--diagnostic-format=json"]);
    assert_rejected(&rejected_call, &[r#""code":"proof.call-precondition""#]);
    let diagnostic = String::from_utf8_lossy(&rejected_call.stderr);
    assert!(
        diagnostic.contains("requires data.len == 2"),
        "{diagnostic}"
    );
    assert!(
        diagnostic.contains(r#""affine_facts":[{"constant":"#),
        "{diagnostic}"
    );

    fs::write(&entry, source.replace("assert a < h", "assert h < a")).unwrap();
    assert_rejected(
        &run(&["check", "--diagnostic-format=json"]),
        &["proof.assertion", "assert h < a"],
    );
    fs::write(
        &entry,
        source.replace(
            "    data[0]\n}\n\nfunction main",
            "    0\n}\n\nfunction main",
        ),
    )
    .unwrap();
    let rejected_return = run(&["check", "--diagnostic-format=json"]);
    assert_rejected(&rejected_return, &[r#""code":"proof.postcondition""#]);
    let diagnostic = String::from_utf8_lossy(&rejected_return.stderr);
    assert!(
        diagnostic.contains(r#""goal":"ensures forall(i, data.len, snapshot(data)[i] == result)""#),
        "{diagnostic}"
    );
}

fn append_natural_proofs(source: &mut String) {
    use std::fmt::Write;

    for bound in 1..40 {
        let extent = format!("to_natural(a) + {bound}");
        let inner = format!("forall(third, {extent}, third < {extent})");
        let goal = format!("forall(second, {extent}, {inner})");
        let hint = format!(
            "prove_forall(second, {extent}, {inner}, prove_forall(third, {extent}, third < {extent}, true))"
        );
        writeln!(
            source,
            "        assert prove_forall(first, {extent}, {goal}, {hint})"
        )
        .unwrap();
    }
}
