use super::*;
use std::os::unix::process::CommandExt;

#[test]
fn both_compilers_run_the_pinned_package_test_list() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let root = fixture.0.join("test-suite");
    for (name, code, output) in [("first", 0, "A"), ("fails", 7, "B"), ("last", 0, "C")] {
        let package = root.join("tests").join(name);
        fs::create_dir_all(&package).unwrap();
        fs::write(
            package.join("package.truss"),
            format!("package \"{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(
            package.join("main.truss"),
            format!("function main() -> UInt8 effects {{ write_stdout }} {{ write_byte('{output}'); {code} }}"),
        )
        .unwrap();
        succeed(provider_cli(&package, "lock", &[]));
    }
    let list = root.join("package.tests");
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .arg("test")
                    .arg(&root)
                    .args(args),
            )
        };

        fs::write(&list, b"first\r\n\nlast").unwrap();
        assert_eq!(succeed(run(&[])), b"AC");

        let mut long_list = vec![b'\n'; 20 * 1024];
        long_list.extend_from_slice(b"first\nlast\n");
        fs::write(&list, long_list).unwrap();
        assert_eq!(succeed(run(&[])), b"AC");

        fs::write(&list, b"first\nfails\nlast\n").unwrap();
        let result = run(&[]);
        assert_eq!(result.status.code(), Some(1));
        assert_eq!(result.stdout, b"ABC");
        assert!(String::from_utf8_lossy(&result.stderr).contains("test fails failed"));

        assert_eq!(
            succeed(run(&["--list"])),
            b"first\trun\nfails\trun\nlast\trun\n"
        );
        assert_eq!(succeed(run(&["--list", "--case", "last"])), b"last\trun\n");
        assert_eq!(
            succeed(run(&[
                "--case", "last", "--case", "first", "--case", "last"
            ])),
            b"AC"
        );
        let result = run(&["--case", "first", "--case", "las"]);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8_lossy(&result.stderr).contains("unknown test case: las"));

        fs::write(&list, b"first\n../last\n").unwrap();
        let result = run(&["--case", "first"]);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8_lossy(&result.stderr).contains("one test package name per line"));

        fs::write(&list, b"first\nfirst check\n").unwrap();
        let result = run(&[]);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());

        let aliased = root.join("tests/aliased");
        std::os::unix::fs::symlink(root.join("tests/last"), &aliased).unwrap();
        fs::write(&list, b"aliased\n").unwrap();
        let result = run(&[]);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        fs::remove_file(aliased).unwrap();
    }
}

#[test]
fn both_compilers_test_checked_replayed_and_rejected_truss_sources() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let root = fixture.0.join("proof-suite");
    let valid = root.join("tests/valid");
    let replay = root.join("tests/receipt");
    let rejected = root.join("tests/rejected");
    for (path, name) in [
        (&valid, "valid"),
        (&replay, "receipt"),
        (&rejected, "rejected"),
    ] {
        fs::create_dir_all(path).unwrap();
        fs::write(
            path.join("package.truss"),
            format!("package \"{name}\" {{}}\n"),
        )
        .unwrap();
        let input = if name == "rejected" { "2" } else { "1" };
        let result = if name == "receipt" { "0" } else { "value" };
        fs::write(
            path.join("main.truss"),
            format!("function main() -> UInt8 {{ let value: UInt8 = 1; proof {{ assert value == {input} }}; {result} }}\n"),
        )
        .unwrap();
        succeed(provider_cli(path, "lock", &[]));
    }

    let list = root.join("package.tests");
    let cache = replay.join("build/aarch64-apple-darwin/.proof-cache");
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .arg("test")
                    .arg(&root)
                    .args(args),
            )
        };
        let expectations = b"valid check\nreceipt replay\nrejected reject proof.assertion\n";
        fs::write(&list, expectations).unwrap();
        assert_eq!(
            succeed(run(&["--list"])),
            b"valid\tcheck\nreceipt\treplay\nrejected\treject\n"
        );
        assert_eq!(run(&["--case", "receipt"]).status.code(), Some(1));
        fs::write(&list, b"receipt run\n").unwrap();
        assert!(succeed(run(&["--case", "receipt"])).is_empty());
        assert!(cache.is_file());
        assert!(!cache.with_file_name("receipt").exists());
        fs::write(&list, expectations).unwrap();
        assert!(succeed(run(&[])).is_empty());
        fs::write(&cache, b"not a proof receipt").unwrap();
        assert_eq!(run(&["--case", "receipt"]).status.code(), Some(1));
        fs::remove_file(&cache).unwrap();

        fs::write(
            &list,
            b"valid reject proof.assertion\nrejected reject proof.call-precondition\n",
        )
        .unwrap();
        for name in ["valid", "rejected"] {
            let result = run(&["--case", name]);
            assert_eq!(result.status.code(), Some(1));
            assert!(
                String::from_utf8_lossy(&result.stderr).contains(&format!("test {name} failed"))
            );
        }

        fs::write(&list, b"rejected reject proof.assertion\n").unwrap();
        let lock = rejected.join("package.lock");
        let approved = fs::read(&lock).unwrap();
        fs::write(&lock, b"stale\n").unwrap();
        assert_eq!(run(&[]).status.code(), Some(1));
        fs::write(&lock, approved).unwrap();
    }
}

#[test]
fn both_compilers_select_affected_package_tests_from_their_inputs() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let root = fixture.0.join("affected-suite");
    let manifest = root.join("package.tests");
    let cases = b"source check\nreceipt replay\nrejection reject proof.assertion\ntracked run tracked data.txt\nlive\n";
    let baseline = root.join("build/aarch64-apple-darwin/.test-baseline");
    let receipt = root.join("tests/receipt/build/aarch64-apple-darwin/.proof-cache");
    let tracked_input = root.join("tests/tracked/data.txt");
    let proof =
        "function main() -> UInt8 { let value: UInt8 = 1; proof { assert value == 1 }; 0 }\n";
    for (name, source) in [
        ("receipt", proof),
        (
            "rejection",
            "function main() -> UInt8 { let value: UInt8 = 1; proof { assert value == 2 }; 0 }\n",
        ),
        (
            "tracked",
            "function main() -> UInt8 effects { write_stdout } { write_byte('T'); 0 }\n",
        ),
        (
            "live",
            "function main() -> UInt8 effects { write_stdout } { write_byte('L'); 0 }\n",
        ),
        ("added", "function main() -> UInt8 { 0 }\n"),
    ] {
        let package = root.join("tests").join(name);
        fs::create_dir_all(&package).unwrap();
        fs::write(
            package.join("package.truss"),
            format!("package \"{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(package.join("main.truss"), source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
    }
    fs::write(&tracked_input, b"old input\n").unwrap();

    let checked = root.join("tests/source");
    fs::create_dir_all(&checked).unwrap();
    fs::write(
        checked.join("package.truss"),
        test_dependency_manifest("source", "Step", "step"),
    )
    .unwrap();
    let checked_source = checked.join("main.truss");
    let main = "function main() -> UInt8 imports S = Step { S.value() }\n";
    fs::write(&checked_source, main).unwrap();
    let store = checked.join("packages/fixture");
    for (id, package_manifest, module) in [
        (
            "step",
            "package \"fixture/step\" {}\n".into(),
            "contract Step { function value() -> UInt8 terminates }\n",
        ),
        (
            "inline-step",
            test_dependency_manifest("fixture/inline-step", "Leaf", "leaf"),
            "implementation Inline of Step { function value() -> UInt8 imports L = Leaf { L.value() } }\n",
        ),
        (
            "leaf",
            "package \"fixture/leaf\" {}\n".into(),
            "contract Leaf { function value() -> UInt8 terminates }\n",
        ),
        (
            "inline-leaf",
            "package \"fixture/inline-leaf\" {}\n".into(),
            "implementation Inline of Leaf { function value() -> UInt8 { 1 } }\n",
        ),
    ] {
        let package = store.join(id).join("1.0.0");
        fs::create_dir_all(&package).unwrap();
        fs::write(package.join("package.truss"), package_manifest).unwrap();
        fs::write(package.join("module.truss"), module).unwrap();
    }
    let transitive = store.join("inline-leaf/1.0.0/module.truss");
    let transitive_before = fs::read(&transitive).unwrap();
    succeed(provider_cli(&checked, "lock", &[]));

    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let run = |command: &str, directory: &Path, args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .arg(command)
                    .arg(directory)
                    .args(args),
            )
        };
        let tests = |args: &[&str]| run("test", &root, args);
        let preview = || String::from_utf8(succeed(tests(&["--affected", "--list"]))).unwrap();
        fs::write(&manifest, cases).unwrap();
        succeed(run("build", &root.join("tests/receipt"), &[]));
        let previous = fs::read(&baseline).ok();
        assert!(preview().contains("source\tcheck\tnew"));
        assert_eq!(fs::read(&baseline).ok(), previous);
        assert_eq!(succeed(tests(&[])), b"TL");
        let saved = fs::read(&baseline).unwrap();
        let saved_receipt = fs::read(&receipt).unwrap();
        assert_eq!(
            preview(),
            "source\tcheck\tunchanged\nreceipt\treplay\tunchanged\nrejection\treject\tunchanged\ntracked\trun\tunchanged\nlive\trun\tdynamic\n"
        );
        assert_eq!(succeed(tests(&["--affected"])), b"L");

        let renamed = bounded_output(
            Command::new(compiler)
                .arg0("alias")
                .env("PATH", "/nonexistent")
                .args(["test", "--affected", "--list"])
                .arg(&root),
        );
        assert_eq!(String::from_utf8(succeed(renamed)).unwrap(), preview());

        fs::write(
            &checked_source,
            format!("// current case source changed\n{main}"),
        )
        .unwrap();
        assert!(preview().contains("source\tcheck\tchanged"));
        fs::write(&checked_source, main).unwrap();

        fs::write(
            &transitive,
            "implementation Inline of Leaf { function value() -> UInt8 { 2 } }\n",
        )
        .unwrap();
        assert_eq!(tests(&["--affected"]).status.code(), Some(1));
        succeed(run("lock", &checked, &[]));
        assert!(preview().contains("source\tcheck\tchanged"));
        assert_eq!(succeed(tests(&["--affected"])), b"L");
        fs::write(&transitive, &transitive_before).unwrap();
        succeed(run("lock", &checked, &[]));

        fs::write(&tracked_input, b"new input\n").unwrap();
        assert!(preview().contains("tracked\trun\tchanged"));
        assert_eq!(succeed(tests(&["--affected"])), b"TL");
        fs::write(&tracked_input, b"old input\n").unwrap();
        fs::remove_file(&tracked_input).unwrap();
        assert_eq!(tests(&["--affected"]).status.code(), Some(1));
        let external = fixture.0.join("outside.txt");
        fs::write(&external, b"old input\n").unwrap();
        std::os::unix::fs::symlink(&external, &tracked_input).unwrap();
        assert_eq!(tests(&["--affected"]).status.code(), Some(1));
        fs::remove_file(&tracked_input).unwrap();
        fs::write(&tracked_input, b"old input\n").unwrap();

        fs::write(&receipt, b"corrupt receipt\n").unwrap();
        assert!(preview().contains("receipt\treplay\tchanged"));
        let failed = tests(&["--affected"]);
        assert_eq!(failed.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&failed.stderr).contains("test receipt failed"));
        assert_eq!(tests(&[]).status.code(), Some(1));
        fs::write(&receipt, saved_receipt).unwrap();
        assert_eq!(fs::read(&baseline).unwrap(), saved);

        fs::write(
            &manifest,
            b"source check\nreceipt replay\ntracked run tracked data.txt\nadded check\n",
        )
        .unwrap();
        let plan = preview();
        assert!(
            plan.ends_with("rejection\t-\tremoved\nlive\t-\tremoved\n"),
            "{plan}"
        );
        assert!(plan.contains("added\tcheck\tnew"), "{plan}");
        fs::write(&manifest, cases).unwrap();
        fs::write(&baseline, b"corrupt baseline\n").unwrap();
        assert_eq!(succeed(tests(&["--affected"])), b"TL");
        fs::write(&baseline, saved).unwrap();
    }
}

fn test_dependency_manifest(package: &str, contract: &str, dependency: &str) -> String {
    format!(
        "package \"{package}\" {{\n    requires {contract} from \"fixture/{dependency}\" version \"1.0.0\"\n    bind {contract} to provider \"fixture/inline-{dependency}\" version \"1.0.0\"\n}}\n"
    )
}

#[test]
fn both_compilers_test_alternate_package_locations_with_current_sources() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let root = fixture.0.join("suite");
    let case = root.join("fixtures/driver");
    fs::create_dir_all(&case).unwrap();
    fs::write(case.join("package.truss"), "package \"driver\" {}\n").unwrap();
    fs::write(
        case.join("main.truss"),
        "function main() -> UInt8 { if value() == 7 { 0 } else { 1 } }\n",
    )
    .unwrap();
    fs::write(root.join("main.truss"), "function main() -> UInt8 { 2 }\n").unwrap();
    fs::write(
        root.join("override.truss"),
        "function preferred() -> UInt8 { 0 }\n",
    )
    .unwrap();
    fs::write(
        case.join("override.truss"),
        "function preferred() -> UInt8 { 1 }\n",
    )
    .unwrap();
    let helper = root.join("helper.truss");
    let manifest = root.join("package.tests");
    let good = "function value() -> UInt8 { 6 + preferred() }\n";
    succeed(provider_cli(&case, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let run = |flags: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .arg("test")
                    .arg(&root)
                    .args(flags),
            )
        };
        fs::write(&helper, good).unwrap();
        fs::write(
            &manifest,
            "projection at fixtures/driver with . run tracked\n",
        )
        .unwrap();
        assert_eq!(succeed(run(&["--list", "--paths"])), b"fixtures/driver\n");
        assert!(succeed(run(&[])).is_empty());
        fs::write(root.join("override.truss"), b"\xff").unwrap();
        assert_eq!(
            succeed(run(&["--affected", "--list"])),
            b"projection\trun\tunchanged\n"
        );
        fs::write(&helper, "function value() -> UInt8 { 0 }\n").unwrap();
        assert_eq!(
            succeed(run(&["--affected", "--list"])),
            b"projection\trun\tchanged\n"
        );
        assert_eq!(run(&["--case", "projection"]).status.code(), Some(1));
        fs::write(&manifest, "escape at ../driver check\n").unwrap();
        assert_eq!(run(&["--list"]).status.code(), Some(1));
        fs::write(&manifest, "alias at alias check\n").unwrap();
        let alias = root.join("alias");
        std::os::unix::fs::symlink(&case, &alias).unwrap();
        assert_eq!(run(&[]).status.code(), Some(1));
        fs::remove_file(&alias).unwrap();
    }
}
