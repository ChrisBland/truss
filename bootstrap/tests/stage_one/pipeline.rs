use super::*;

#[test]
fn both_compilers_run_the_owned_buffer_pipeline() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../programs/parallel-pipeline");
    let package = fixture.0.join("parallel-pipeline");
    fs::create_dir(&package).unwrap();
    for file in [
        "package.truss",
        "package.lock",
        "main.truss",
        "worker.truss",
    ] {
        fs::copy(source.join(file), package.join(file)).unwrap();
    }
    compiler_package::copy_dependencies(&package);
    let tool = Path::new(env!("CARGO_BIN_EXE_truss"));

    for compiler in [tool, stage_one.as_path()] {
        let invoke = |arguments: &[&str]| {
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(arguments)
                .output()
                .unwrap()
        };
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        assert_eq!(
            succeed(invoke(&["run"])),
            b"parallel pipeline verified both frames, backpressure, and cancellation\n"
        );
        if compiler == stage_one {
            let image = package.join("build/aarch64-apple-darwin/parallel-pipeline");
            let report = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            for claim in [
                "scope channel allocation extent and typed receiver reclamation",
                "pthread_create.scoped-view",
                "pthread_join.visibility",
            ] {
                assert!(report.contains(claim), "{report}");
            }
        }
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}
