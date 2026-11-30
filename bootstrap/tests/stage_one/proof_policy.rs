use super::*;

fn check(compiler: &Path, package: &Path, action: &str) -> Output {
    bounded_output(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(package)
            .arg(action),
    )
}

#[test]
fn both_compilers_skip_wide_unreachable_bodies_before_spending_proof_work() {
    let fixture = Fixture::new();
    let c1 = fixture.stage_one();
    let package = fixture.0.join("unreachable-proof-work");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"unreachable-proof-work\" {}\n",
    )
    .unwrap();
    let source = format!(
        "function main() -> UInt8 ensures result == 0 {{\nif false {{\n{}\n}}\n0\n}}\n",
        "();\n".repeat(17_000),
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), c1.as_path()] {
        succeed(check(compiler, &package, "build"));
        succeed(bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["check", "--replay-only"]),
        ));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/unreachable-proof-work"),
        )));
    }

    // A wide unreachable arm must not prevent the actual postcondition from
    // being checked, including when it is false.
    fs::write(
        &entry,
        source.replace("ensures result == 0", "ensures result == 1"),
    )
    .unwrap();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), c1.as_path()] {
        assert_rejected(
            &check(compiler, &package, "check"),
            &[
                "postcondition is not established",
                "source verification failed to establish a proof obligation",
            ],
        );
    }
}

#[test]
fn bootstrap_still_limits_actual_proof_evaluation_and_publishes_no_image() {
    let fixture = Fixture::new();
    let package = fixture.0.join("executed-proof-work");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"executed-proof-work\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        format!(
            "function main() -> UInt8 ensures result == 0 {{\n{}0\n}}\n",
            "();\n".repeat(17_000),
        ),
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    assert_rejected(
        &check(Path::new(env!("CARGO_BIN_EXE_truss")), &package, "build"),
        &["proof evaluation budget exhausted"],
    );
    assert!(
        !package
            .join("build/aarch64-apple-darwin/executed-proof-work")
            .exists(),
        "an exhausted proof must not publish an executable"
    );
}
