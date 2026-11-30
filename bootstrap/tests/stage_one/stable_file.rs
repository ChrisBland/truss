use super::*;

const CONTRACT: &str = "packages/test/file-window/1.0.0/module.truss";
const PROVIDER: &str = "packages/test/file-window/local/1.0.0/macos/module.truss";

#[test]
fn both_compilers_check_stable_file_images() {
    let fixture = Fixture::new();
    let package = fixture.0.join("stable-file-image");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        include_str!("../fixtures/stable-file-image/package.truss"),
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        include_str!("../fixtures/stable-file-image/main.truss"),
    )
    .unwrap();
    for (name, path, source) in [
        (
            "file-window",
            CONTRACT,
            include_str!("../fixtures/stable-file-image/contract.truss"),
        ),
        (
            "file-window/local",
            PROVIDER,
            include_str!("../fixtures/stable-file-image/provider.truss"),
        ),
    ] {
        let module = package.join(path);
        let release = module.parent().unwrap();
        fs::create_dir_all(release).unwrap();
        fs::write(
            release.join("package.truss"),
            format!("package \"test/{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(module, source).unwrap();
    }
    fs::write(
        package.join("packages/test/file-window/local/1.0.0/package.truss"),
        "package \"test/file-window/local\" {\n    variant \"aarch64-apple-darwin\" path \"macos\"\n}\n",
    )
    .unwrap();

    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let invoke = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };

    let public = fs::read_to_string(package.join("main.truss")).unwrap();
    let direct = fs::read_to_string(package.join(PROVIDER)).unwrap();
    let other = public
        .replace(
            "file: &F.File, start",
            "file: &F.File, other: &F.File, start",
        )
        .replace(
            "read(file), write(output)",
            "read(file), read(other), write(output)",
        )
        .replace(
            "F.exact(file, start, output)",
            "F.exact(other, start, output)",
        );
    let copied = direct.replace(
        "let size = host_regular_length(file.descriptor)",
        "let raw = file.descriptor\n        let size = host_regular_length(raw)",
    );
    let shifted = direct.replace(
        "assert same_bytes(output, 0, file_image(file), at, used + count)",
        "assert same_bytes(output, 0, file_image(file), at + 1, used + count - 1)",
    );
    let wrong = direct.replace(
        "host_positioned_read(file.descriptor, output, at)",
        "host_positioned_read(0, output, at)",
    );
    let overrun = direct.replace("at <= file_extent(file) and ", "");
    let stream = direct
        .replace(
            "output: &mutable Slice<UInt8>, at: UnsignedWord)\n        -> UnsignedWord effects",
            "output: &mutable Slice<UInt8>)\n        -> UnsignedWord effects",
        )
        .replace("= \"file_read_at\";", "= \"read\";")
        .replace(
            "host_positioned_read(file.descriptor, output, at)",
            "host_positioned_read(file.descriptor, output)",
        );
    let closes = direct
        .replace("    const SIGNED_CAPACITY", r#"    external function close_fd(descriptor: UInt32) -> UInt32 effects { host_io } = "close";

    const SIGNED_CAPACITY"#)
        .replace("        let size = host_regular_length", "        close_fd(file.descriptor);\n        let size = host_regular_length");
    let resizes = direct
        .replace("    const SIGNED_CAPACITY", r#"    external function truncate_fd(descriptor: UInt32, extent: UnsignedWord) -> UInt32 effects { host_io } = "file_resize";

    const SIGNED_CAPACITY"#)
        .replace("        let size = host_regular_length", "        truncate_fd(file.descriptor, 0);\n        let size = host_regular_length");
    let cases = [
        ("main.truss", &public, &other, "proof.call-precondition"),
        (PROVIDER, &direct, &copied, "proof.unestablished"),
        (PROVIDER, &direct, &shifted, "proof.assertion"),
        (PROVIDER, &direct, &wrong, "proof.unestablished"),
        (PROVIDER, &direct, &overrun, "proof.unestablished"),
        (PROVIDER, &direct, &stream, "proof.unestablished"),
        (PROVIDER, &direct, &closes, "proof.unestablished"),
        (PROVIDER, &direct, &resizes, "proof.unestablished"),
    ];
    for compiler in [c0, c1.as_path()] {
        succeed(invoke(compiler, &["lock"]));
        succeed(invoke(compiler, &["build"]));
        succeed(invoke(compiler, &["check", "--replay-only"]));
        for (path, original, invalid, diagnostic) in cases {
            assert_ne!(original, invalid);
            fs::write(package.join(path), invalid).unwrap();
            succeed(invoke(compiler, &["lock"]));
            assert_rejected(
                &invoke(compiler, &["check", "--diagnostic-format=json"]),
                &[diagnostic],
            );
            assert_rejected(
                &invoke(
                    compiler,
                    &["check", "--replay-only", "--diagnostic-format=json"],
                ),
                &["proof."],
            );
            fs::write(package.join(path), original).unwrap();
        }
    }
}

#[test]
fn both_compilers_replay_published_stable_file_provider() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library");
    let author = fixture.0.join("owner");
    compiler_package::copy_published_package(
        &library.join("io/files/local"),
        &author,
        Some("macos"),
    );
    compiler_package::copy_dependencies(&author);
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(args),
        )
    };
    let proof = author.join("macos/package.proof");
    let published = fs::read(&proof).unwrap();
    let source = author.join("macos/darwin_files.truss");
    let original = fs::read_to_string(&source).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &["proof", "check"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(run(compiler, &["proof", "update"]));
        assert_eq!(fs::read(&proof).unwrap(), published);
    }
    let (before, stable) = original.split_once("    function read_at_stable(").unwrap();
    for replacement in [
        "let count = host_read_at(file.error, output, offset)",
        "let shifted = offset + 1\n        let count = host_read_at(file.descriptor, output, shifted)",
    ] {
        let changed = stable.replacen(
            "let count = host_read_at(file.descriptor, output, offset)",
            replacement,
            1,
        );
        assert_ne!(changed, stable);
        fs::write(
            &source,
            format!("{before}    function read_at_stable({changed}"),
        )
        .unwrap();
        for compiler in compilers {
            assert_rejected(&run(compiler, &["proof", "update"]), &["package.proof"]);
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}
