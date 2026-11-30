use super::*;

#[test]
fn both_compilers_check_and_link_nonblocking_pipes() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/system/pipe");
    for (compiler, directory) in [
        (bootstrap, "bootstrap"),
        (stage_one.as_path(), "self-hosted"),
    ] {
        let package = fixture.0.join(directory);
        fs::create_dir(&package).unwrap();
        for name in ["main.truss", "package.truss", "package.lock"] {
            fs::copy(
                source.join("tests/lifecycle").join(name),
                package.join(name),
            )
            .unwrap();
        }
        compiler_package::copy_dependencies(&package);
        let invoke = |arguments: &[&str]| {
            bounded_output(Command::new(compiler).current_dir(&package).args(arguments))
        };
        succeed(invoke(&["build", "--locked", "--offline"]));
        succeed(invoke(&["check", "--locked", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/darwin-pipe-lifecycle");
        succeed(bounded_output(&mut Command::new(&image)));
        if compiler == stage_one {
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
                "verified 12 linked host ABI adapters",
                "darwin.libSystem.pipe.owned-descriptor-pair.v1",
                "pipe_no_signal",
                "F_SETNOSIGPIPE suppresses SIGPIPE",
                "darwin.libSystem.ioctl.nonblocking.v1",
                "darwin.libSystem.read.exclusive-byte-span.v1",
                "darwin.libSystem.write.shared-byte-span.v1",
            ] {
                assert!(report.contains(expected), "{report}");
            }
        }
        fs::copy(
            source.join("tests/released-owner/main.truss"),
            package.join("main.truss"),
        )
        .unwrap();
        assert_rejected(&invoke(&["check", "--locked"]), &["uninitialized"]);
    }
}
