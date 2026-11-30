use super::*;

#[test]
fn both_compilers_link_and_check_the_darwin_entropy_provider() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/crypto/random/tests/entropy");
    let package = fixture.0.join("entropy");
    fs::create_dir(&package).unwrap();
    for file in ["package.truss", "package.lock", "main.truss"] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    compiler_package::copy_dependencies(&package);
    let image = package.join("build/aarch64-apple-darwin/random-darwin-entropy");
    for compiler in [bootstrap, stage_one.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(invoke(&["build", "--locked", "--offline"]));
        succeed(invoke(&["check", "--locked", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));
    }
    let report = String::from_utf8(succeed(provider_cli(
        &package,
        "verify",
        &[
            OsStr::new("--host"),
            OsStr::new("--image"),
            image.as_os_str(),
        ],
    )))
    .unwrap();
    for expected in [
        "verified 1 linked host ABI adapters",
        "darwin.libSystem.getentropy.exclusive-byte-span.kernel-entropy.v1",
        "fills the entire offered writable span on success",
    ] {
        assert!(report.contains(expected), "{report}");
    }
}
