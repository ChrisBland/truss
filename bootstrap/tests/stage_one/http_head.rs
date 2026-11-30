use super::*;

#[test]
fn both_compilers_prove_http_head_call_history() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("http-head-history");
    fs::create_dir(&package).unwrap();
    let tracked = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../library/network/http/tests/head-call-history");
    for name in ["main.truss", "package.truss", "package.lock"] {
        fs::copy(tracked.join(name), package.join(name)).unwrap();
    }
    compiler_package::copy_dependencies(&package);
    let entry = package.join("main.truss");
    let source = fs::read_to_string(&entry).unwrap();
    let lock = fs::read_to_string(package.join("package.lock")).unwrap();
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
        fs::write(&entry, &source).unwrap();
        succeed(run(&["lock"]));
        assert_eq!(
            fs::read_to_string(package.join("package.lock")).unwrap(),
            lock
        );
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/http-head-call-history"),
        )));

        for (original, changed) in [
            (
                "head_byte(state, &input[at..at + 1])",
                "state[EXAMINED] = at + 1",
            ),
            ("if matched != 4 {", "if matched <= 4 {"),
        ] {
            assert_eq!(source.matches(original).count(), 1);
            fs::write(&entry, source.replace(original, changed)).unwrap();
            succeed(run(&["lock"]));
            assert!(!run(&["check", "--replay-only"]).status.success());
            assert_rejected(
                &run(&["check", "--diagnostic-format=json"]),
                &[
                    "proof.assertion",
                    "proof.postcondition",
                    "proof.unestablished",
                ],
            );
        }
    }
}
