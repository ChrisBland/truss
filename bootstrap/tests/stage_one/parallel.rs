use super::*;

const APPLICATION: &str = r#"
function adjust(values: &mutable Slice<UInt32>) -> ()
    effects { read(values), write(values) }
    terminates
{
    let mutable at: UnsignedWord = 0
    while at < values.len invariant at <= values.len decreases values.len - at {
        values[at] = wrapping_add(values[at], UInt32(7))
        at = at + 1
    }
}

function main() -> UInt8 effects { host_io } {
    let mutable values: [UInt32; 4] = [10, 20, 30, 4294967294]
    if parallel_each(adjust, &mutable values[0..2], &mutable values[2..4]) == false {
        return 1
    }
    if values[0] == 17 and values[1] == 27 and values[2] == 37 and values[3] == 5 { 0 } else { 2 }
}
"#;

#[test]
fn both_compilers_run_scoped_parallel_transforms_on_disjoint_views() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("parallel");
    fs::create_dir(&package).unwrap();
    let source = package.join("main.truss");
    fs::write(package.join("package.truss"), "package \"parallel\" {}\n").unwrap();
    fs::write(&source, APPLICATION).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let image = package.join("build/aarch64-apple-darwin/parallel");
    for compiler in compilers {
        succeed(command(compiler, &["build"]));
        succeed(command(compiler, &["check", "--replay-only"]));
        for _ in 0..16 {
            succeed(bounded_output(&mut Command::new(&image)));
        }
        if compiler == stage_one {
            let report = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            assert!(report.contains("darwin.libSystem.pthread_create.scoped-view.v1"));
            assert!(report.contains("darwin.libSystem.pthread_join.visibility.v1"));
        }
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    for (before, after) in [
        ("&mutable values[2..4]", "&mutable values[1..4]"),
        ("    terminates", ""),
        ("effects { host_io }", ""),
    ] {
        fs::write(&source, APPLICATION.replace(before, after)).unwrap();
        for compiler in compilers {
            let result = command(compiler, &["check"]);
            assert_rejected(&result, &["borrow", "terminat", "effect", "parallel_each"]);
            if compiler == stage_one && before == "    terminates" {
                assert!(
                    String::from_utf8_lossy(&result.stderr).contains(
                        "parallel_each requires a terminating worker with a mutable slice and optional shared slice"
                    ),
                    "{}",
                    String::from_utf8_lossy(&result.stderr),
                );
            }
        }
    }
}

const SHARED: &str = r#"
function sum_from(values: &mutable Slice<UInt32>, table: &Slice<UInt32>) -> ()
    effects { read(values), write(values), read(table) } terminates
{
    if table.len == 0 { return }
    let increment = table[0]
    let mutable i: UnsignedWord = 0
    while i < values.len invariant i <= values.len decreases values.len - i {
        values[i] = wrapping_add(values[i], increment)
        i = i + 1
    }
}

function main() -> UInt8 effects { host_io } {
    let mutable values: [UInt32; 5] = [10, 20, 30, 40, 13]
    if parallel_each(sum_from, &mutable values[0..2], &mutable values[2..4], &values[4..5]) == false { return 1 }
    if values[0] == 23 and values[1] == 33 and values[2] == 43 and values[3] == 53 and values[4] == 13 {
        0
    } else { 2 }
}
"#;

const JOINED: &str = include_str!("../fixtures/parallel-join.truss");

#[test]
fn both_compilers_lend_the_same_shared_slice_to_disjoint_parallel_workers() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("shared");
    fs::create_dir(&package).unwrap();
    let source = package.join("main.truss");
    fs::write(
        package.join("package.truss"),
        "package \"shared-parallel\" {}\n",
    )
    .unwrap();
    fs::write(&source, SHARED).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let targets = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let build = |target: &Path, action: &str| {
        bounded_output(
            Command::new(target)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg(action),
        )
    };
    let image = package.join("build/aarch64-apple-darwin/shared-parallel");
    for target in targets {
        succeed(build(target, "build"));
        succeed(bounded_output(&mut Command::new(&image)));
        if target == stage_one {
            succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            ));
        }
    }
    fs::write(&source, SHARED.replace("&values[4..5]", "&values[1..3]")).unwrap();
    for target in targets {
        let out = build(target, "check");
        assert_rejected(&out, &["borrow", "overlap", "alias"]);
    }

    fs::write(&source, JOINED).unwrap();
    for target in targets {
        succeed(build(target, "build"));
        succeed(bounded_output(
            Command::new(target)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["check", "--replay-only"]),
        ));
        succeed(bounded_output(&mut Command::new(&image)));
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    for (before, after) in [
        ("values[1] = previous", "values[1] = common[0]"),
        ("input[4] == old(input[3])", "input[4] == old(input[2])"),
        ("else { unchanged(input) }", "else { input[0] == 0 }"),
    ] {
        assert!(JOINED.contains(before));
        fs::write(&source, JOINED.replace(before, after)).unwrap();
        for target in targets {
            let out = build(target, "check");
            assert_rejected(&out, &["proof", "postcondition", "verification"]);
            assert!(
                !String::from_utf8_lossy(&out.stderr).contains("budget"),
                "{out:?}"
            );
        }
    }
}

#[test]
fn both_compilers_check_parallel_transform_and_reject_invalid_loans() {
    let fixture = Fixture::new();
    let package = fixture.0.join("parallel-transform");
    fs::create_dir(&package).unwrap();
    let bootstrap = Path::new(env!("CARGO_MANIFEST_DIR"));
    let sources = bootstrap.join("tests/fixtures/parallel-transform");
    for file in ["main.truss", "package.truss", "transform.truss"] {
        fs::copy(sources.join(file), package.join(file)).unwrap();
    }
    let kernel = package.join("transform.truss");
    let source = fs::read_to_string(&kernel).unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();
    let targets = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let command = |target: &Path, args: &[&str]| {
        bounded_output(
            Command::new(target)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    fs::write(&kernel, format!("{source}\n{INTERIOR_TRANSFORM}")).unwrap();
    for target in targets {
        succeed(command(target, &["build"]));
        succeed(command(target, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/parallel-transform"),
        )));
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    for (before, after, diagnostics) in [
        (
            "scramble(values[at], multiplier, increment)",
            "scramble(values[at], multiplier, multiplier)",
            ["proof.loop-invariant-back", "proof.loop-invariant-back"],
        ),
        (
            "scramble(values[at], multiplier, increment)",
            "scramble(0, multiplier, increment)",
            ["proof.loop-invariant-back", "proof.loop-invariant-back"],
        ),
        (
            "transform(values, factors)\n        true",
            "transform(&mutable values[0..middle], factors)\n        true",
            ["proof.postcondition", "proof.postcondition"],
        ),
        (
            "&mutable values[middle..end], factors)",
            "&mutable values[middle..middle], factors)",
            ["proof.postcondition", "proof.postcondition"],
        ),
        (
            "&mutable values[middle..end], factors)\n    }",
            "&mutable values[middle..end], factors)\n        true\n    }",
            ["proof.postcondition", "proof.postcondition"],
        ),
        (
            "increment: UInt64) -> UInt64\n    terminates",
            "increment: UInt64) -> UInt64\n    requires increment == 0\n    terminates",
            ["source.elaboration", "source.11"],
        ),
    ] {
        assert!(source.contains(before));
        fs::write(&kernel, source.replace(before, after)).unwrap();
        for (target, diagnostic) in targets.into_iter().zip(diagnostics) {
            assert_rejected(
                &command(target, &["check", "--diagnostic-format=json"]),
                &[diagnostic],
            );
        }
    }
}

const INTERIOR_TRANSFORM: &str = r#"
function transform_interior(values: &mutable Slice<UInt64>, factors: &Slice<UInt64>,
    start: UnsignedWord, end: UnsignedWord, serial: Bool) -> Bool
    effects { host_io, read(values), write(values), read(factors) }
    requires start <= end and end <= values.len and factors.len == 2
    ensures if result {
        mapped_elements(values, old(values), start, end - start, scramble, factors[0], factors[1])
        and same_elements_range(values, old(values), 0, start)
        and same_elements_range(values, old(values), end, values.len - end)
    } else { unchanged(values) }
{
    apply_transform(&mutable values[start..end], factors, serial)
}
"#;

#[test]
fn both_compilers_check_directional_byte_mappings() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("byte-mapping");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"byte-mapping\" {}\n",
    )
    .unwrap();
    let source = package.join("main.truss");
    fs::write(&source, BYTE_MAPPING).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for compiler in compilers {
        succeed(command(compiler, &["build"]));
        succeed(command(compiler, &["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/byte-mapping");
        succeed(bounded_output(&mut Command::new(image)));
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    for (before, after, diagnostics) in [
        (
            "ensures mapped_elements(bytes, old(bytes), 0",
            "ensures mapped_elements(old(bytes), bytes, 0",
            ["proof.postcondition", "proof.postcondition"],
        ),
        (
            "bytes[at] = add_offset(bytes[at], offset)",
            "bytes[at] = add_offset(bytes[at], offset)\n        if at > 0 { bytes[0] = 5 }",
            ["proof.loop-invariant-back", "proof.loop-invariant-back"],
        ),
    ] {
        fs::write(&source, BYTE_MAPPING.replace(before, after)).unwrap();
        for (compiler, diagnostic) in compilers.into_iter().zip(diagnostics) {
            assert_rejected(
                &command(compiler, &["check", "--diagnostic-format=json"]),
                &[diagnostic],
            );
        }
    }
}

const BYTE_MAPPING: &str = r#"
function apply_offset(bytes: &mutable Slice<UInt8>, offset: UInt8) -> ()
    effects { read(bytes), write(bytes) }
    ensures mapped_elements(bytes, old(bytes), 0, bytes.len, add_offset, offset)
    terminates
{
    let mutable at: UnsignedWord = 0
    while at < bytes.len
        invariant at <= bytes.len
        invariant mapped_elements(bytes, old(bytes), 0, at, add_offset, offset)
        invariant same_elements_range(bytes, old(bytes), at, bytes.len - at)
        decreases bytes.len - at
    {
        bytes[at] = add_offset(bytes[at], offset)
        at = at + 1
    }
}

function add_offset(value: UInt8, offset: UInt8) -> UInt8 terminates {
    wrapping_add(value, offset)
}

function main() -> UInt8 {
    let mutable bytes: [UInt8; 3] = [0, 100, 255]
    apply_offset(&mutable bytes, 1)
    if bytes[0] == 1 and bytes[1] == 101 and bytes[2] == 0 { 0 } else { 1 }
}
"#;
