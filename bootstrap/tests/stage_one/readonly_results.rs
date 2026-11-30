use super::*;

#[test]
fn both_compilers_check_readonly_call_results_against_exact_arguments() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("readonly-results");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"readonly-result-regression\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/readonly-results/main.truss");
    let later = source.find("function later(").unwrap();
    let second = "let second = score(&values[0..4], 2)";
    let controls = [
        (second, "let second = other(&values[0..4], 2)"),
        (second, "let second = score(&known[0..4], 2)"),
        (second, "let second = score(&values[1..5], 2)"),
        (second, "let second = score(&values[0..5], 2)"),
        (second, "let second = score(&values[0..4], 1)"),
        (
            "values[4] = 55\n    proof { assert same_bytes(values, 0, old(values), 0, 4) }",
            "values[2] = 55",
        ),
    ];
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for tool in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(tool)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/readonly-result-regression"),
        )));
        for (before, after) in controls {
            // Leave the earlier function intact to test result identities
            // when the next function allocates the same proof term slots.
            let tail = &source[later..];
            assert!(tail.contains(before));
            let changed = tail.replacen(before, after, 1);
            fs::write(&entry, format!("{}{changed}", &source[..later])).unwrap();
            assert!(!run(&["check", "--replay-only"]).status.success());
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &["proof.postcondition", "proof.unestablished"],
            );
        }
    }
}

#[test]
fn both_compilers_keep_block_history_inside_the_provider_scope() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("history-scope");
    fs::create_dir(&package).unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/readonly-results/history-client.truss");
    fs::write(
        package.join("package.truss"),
        r#"package "history-scope" {
    requires History from "example/history" version "1.0.0"
    bind History to provider "example/inline-history" version "1.0.0"
}
"#,
    )
    .unwrap();
    let catalog = package.join("packages/example");
    for (name, module) in [
        (
            "history",
            include_str!("../fixtures/readonly-results/history-contract.truss"),
        ),
        (
            "inline-history",
            include_str!("../fixtures/readonly-results/history-provider.truss"),
        ),
    ] {
        let release = catalog.join(name).join("1.0.0");
        fs::create_dir_all(&release).unwrap();
        fs::write(
            release.join("package.truss"),
            format!("package \"example/{name}\" {{}}\n"),
        )
        .unwrap();
        let module = if name == "history" {
            // Formal rows in the shared proof arena link to the next node
            // through their first word. This places a link at the history tag.
            let mut models = (0..31)
                .map(|index| {
                    format!(
                        "    model predicate identity{index}(value: UInt64) {{ value == value }}\n"
                    )
                })
                .collect::<String>();
            models.push_str(
                "    model predicate pair(left: UInt64, right: UInt64) { left == right }\n",
            );
            module.replacen(
                "contract History {\n",
                &format!("contract History {{\n{models}"),
                1,
            )
        } else {
            module.to_owned()
        };
        fs::write(release.join("module.truss"), module).unwrap();
    }

    let forbidden = r#"
function depends_on_hidden_body(left: &Slice<UInt8>, right: &Slice<UInt8>) -> ()
    imports H = History effects { read(left), read(right) }
    requires left.len == 1 and right.len == 1
    requires same_bytes(left, 0, right, 0, 1)
    terminates
{
    let a = H.observe(left)
    let b = H.observe(right)
    proof { assert a == b }
}
"#;
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for tool in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(tool)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/history-scope"),
        )));

        fs::write(&entry, format!("{source}{forbidden}")).unwrap();
        succeed(run(&["lock"]));
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["proof.assertion"],
        );
        assert!(!run(&["check", "--replay-only"]).status.success());

        fs::write(&entry, source).unwrap();
        let provider = catalog.join("inline-history/1.0.0/module.truss");
        let definition = fs::read_to_string(&provider).unwrap();
        let unresolved =
            definition.replacen("block_history(step,", "block_history(missing_step,", 1);
        assert_ne!(unresolved, definition);
        fs::write(&provider, unresolved).unwrap();
        succeed(run(&["lock"]));
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["source.elaboration", "source.11"],
        );
        assert!(!run(&["check", "--replay-only"]).status.success());
        fs::write(provider, definition).unwrap();
    }
}

#[test]
fn both_compilers_check_explicit_deterministic_byte_result_projections() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("deterministic-byte-results");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "deterministic-byte-results" {
    requires Observer from "example/observer" version "1.0.0"
    bind Observer to provider "example/inline-observer" version "1.0.0"
}
"#,
    )
    .unwrap();
    let source = include_str!("../fixtures/deterministic-byte-results/main.truss");
    let contract = include_str!("../fixtures/deterministic-byte-results/contract.truss");
    let catalog = package.join("packages/example");
    for (name, module) in [
        ("observer", contract),
        (
            "inline-observer",
            include_str!("../fixtures/deterministic-byte-results/provider.truss"),
        ),
    ] {
        let release = catalog.join(name).join("1.0.0");
        fs::create_dir_all(&release).unwrap();
        fs::write(
            release.join("package.truss"),
            format!("package \"example/{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(release.join("module.truss"), module).unwrap();
    }
    let interface = catalog.join("observer/1.0.0/module.truss");
    let entry = package.join("main.truss");
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for tool in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(tool)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&interface, contract).unwrap();
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/deterministic-byte-results"),
        )));

        let call = "O.observe(&right[0..count], offset)";
        for changed in [
            source.replace(call, "O.observe(&right[0..count], 0)"),
            source
                .replace(
                    "requires count <= left.len",
                    "requires count > 0 and count <= left.len",
                )
                .replace(call, "O.observe(&right[1..count], offset)"),
            source.replace(
                "assert first.value == second.value",
                "assert first.value == second.position",
            ),
            format!(
                "{source}{}",
                include_str!("../fixtures/deterministic-byte-results/stale.truss.in")
            ),
        ] {
            assert_ne!(changed, source);
            fs::write(&entry, changed).unwrap();
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &["proof.assertion"],
            );
            assert!(!run(&["check", "--replay-only"]).status.success());
        }
        fs::write(&entry, source).unwrap();
        fs::write(
            &interface,
            contract.replace("        deterministic_bytes\n", ""),
        )
        .unwrap();
        succeed(run(&["lock"]));
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["proof.assertion"],
        );
        assert!(!run(&["check", "--replay-only"]).status.success());

        fs::write(&entry, "function main() -> UInt8 { 0 }\n").unwrap();
        fs::write(
            &interface,
            contract.replace("read(input)", "read(input), host_io"),
        )
        .unwrap();
        succeed(run(&["lock"]));
        assert_rejected(
            &run(&["check", "--diagnostic-format=json"]),
            &["proof.unestablished"],
        );
        assert!(!run(&["check", "--replay-only"]).status.success());
    }
}
