use super::*;

#[test]
fn self_hosted_package_streams_source_past_its_previous_capacity() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("package-stream");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"package-stream\" {}",
    )
    .unwrap();
    let source = package.join("main.truss");
    let mut program = b"//".to_vec();
    program.resize(800 * 1024, b'x');
    program
        .extend_from_slice(b"\nfunction main() -> UInt8 ensures result == 37 terminates { 37 }\n");
    fs::write(&source, program).unwrap();
    let run = |args: &[&str]| {
        bounded_output(
            Command::new(&compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    succeed(provider_cli(&package, "lock", &[]));
    succeed(run(&["build"]));
    succeed(run(&["check", "--replay-only"]));
    let image = package.join("build/aarch64-apple-darwin/package-stream");
    assert_eq!(Command::new(&image).status().unwrap().code(), Some(37));
    let report = String::from_utf8(succeed(provider_cli(
        &package,
        "verify",
        &[
            "--image".as_ref(),
            image.as_os_str(),
            "--function".as_ref(),
            "main".as_ref(),
        ],
    )))
    .unwrap();
    assert!(report.contains("verified"), "{report}");

    let mut grown = b"//".to_vec();
    grown.resize(4 * 1024 * 1024 + 1, b'x');
    grown.extend_from_slice(b"\nfunction main() -> UInt8 ensures result == 37 terminates { 37 }\n");
    fs::write(source, grown).unwrap();
    succeed(run(&["build"]));
    succeed(run(&["check", "--replay-only"]));
    assert_eq!(Command::new(&image).status().unwrap().code(), Some(37));
}
