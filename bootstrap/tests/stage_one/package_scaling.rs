use super::*;

fn package_command(compiler: &Path, root: &Path, command: &str, extra: &[&OsStr]) -> Output {
    bounded_output(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .arg(command)
            .arg(root)
            .args(extra),
    )
}

#[test]
fn both_compilers_load_large_manifests_many_sources_and_deep_directories() {
    use std::os::unix::fs::symlink;

    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let root = fixture.0.join("many-sources");
    fs::create_dir(&root).unwrap();
    let manifest = format!(
        "package \"many-sources\" {{ /*{}*/ }}\n",
        "manifest padding ".repeat(2048)
    );
    assert!(manifest.len() > 16 * 1024);
    fs::write(root.join("package.truss"), manifest).unwrap();
    for index in 0..320 {
        fs::write(
            root.join(format!("part-{index:03}.truss")),
            format!(
                "function helper_{index}() -> UInt8 ensures result == {} terminates {{ {} }}\n",
                index % 256,
                index % 256,
            ),
        )
        .unwrap();
    }
    for index in 0..40 {
        let branch = root.join(format!("branch-{index:02}"));
        fs::create_dir(&branch).unwrap();
        fs::write(
            branch.join("empty.truss"),
            format!("function branch_{index}() -> UInt8 {{ 0 }}\n"),
        )
        .unwrap();
    }
    for name in ["nested-package", "dangling-package", "build", "packages"] {
        let ignored = root.join(name);
        fs::create_dir(&ignored).unwrap();
        fs::write(ignored.join("invalid.truss"), "this must not be parsed").unwrap();
    }
    fs::write(
        root.join("nested-package/package.truss"),
        "package \"nested\" {}",
    )
    .unwrap();
    symlink(
        "missing-marker",
        root.join("dangling-package/package.truss"),
    )
    .unwrap();
    let mut deep = root.clone();
    for _ in 0..180 {
        deep.push("a");
    }
    fs::create_dir_all(&deep).unwrap();
    fs::write(
        deep.join("leaf.truss"),
        "function deep_value() -> UInt8 ensures result == 37 terminates { 37 }\n",
    )
    .unwrap();
    fs::write(
        root.join("main.truss"),
        "function main() -> UInt8 { if helper_319() == 63 { deep_value() } else { 1 } }\n",
    )
    .unwrap();

    let mut expected_lock = None;
    for (index, compiler) in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()]
        .into_iter()
        .enumerate()
    {
        succeed(package_command(compiler, &root, "lock", &[]));
        let lock = fs::read(root.join("package.lock")).unwrap();
        if let Some(expected) = &expected_lock {
            assert_eq!(expected, &lock);
        } else {
            expected_lock = Some(lock);
        }
        let image = fixture.0.join(format!("many-sources-{index}"));
        succeed(package_command(
            compiler,
            &root,
            "build",
            &["-o".as_ref(), image.as_os_str()],
        ));
        assert_eq!(Command::new(image).status().unwrap().code(), Some(37));
    }
}

#[test]
fn both_compilers_resolve_large_package_graphs_and_identical_large_locks() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let root = fixture.0.join("many-packages");
    fs::create_dir(&root).unwrap();
    let mut manifest = String::from("package \"many-packages\" {\n");
    for index in 0..520 {
        manifest.push_str(&format!(
            "requires C{index} from \"test/c{index}\" version \"1.0.0\"\n\
             bind C{index} to provider \"test/p{index}\" version \"1.0.0\"\n"
        ));
        for (kind, body) in [
            (
                "c",
                format!(
                    "contract C{index} {{ function value() -> UInt8 ensures result == 0 terminates }}\n"
                ),
            ),
            (
                "p",
                format!(
                    "implementation Inline of C{index} {{ function value() -> UInt8 {{ 0 }} }}\n"
                ),
            ),
        ] {
            let package = root
                .join("packages/test")
                .join(format!("{kind}{index}"))
                .join("1.0.0");
            fs::create_dir_all(&package).unwrap();
            fs::write(
                package.join("package.truss"),
                format!("package \"test/{kind}{index}\" {{}}\n"),
            )
            .unwrap();
            fs::write(package.join("module.truss"), body).unwrap();
        }
    }
    manifest.push_str("}\n");
    fs::write(root.join("package.truss"), manifest).unwrap();
    fs::write(
        root.join("main.truss"),
        "function main() -> UInt8 imports First = C0, Last = C519 { First.value() + Last.value() }\n",
    )
    .unwrap();

    let mut expected_lock = None;
    for (index, compiler) in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()]
        .into_iter()
        .enumerate()
    {
        succeed(package_command(compiler, &root, "lock", &[]));
        let lock = fs::read(root.join("package.lock")).unwrap();
        assert!(lock.len() > 64 * 1024);
        if let Some(expected) = &expected_lock {
            assert_eq!(expected, &lock);
        } else {
            expected_lock = Some(lock);
        }
        let image = fixture.0.join(format!("many-packages-{index}"));
        succeed(package_command(
            compiler,
            &root,
            "build",
            &["-o".as_ref(), image.as_os_str()],
        ));
        assert_eq!(Command::new(image).status().unwrap().code(), Some(0));
    }
}

#[test]
fn publishing_retries_a_small_receipt_reservation_and_replays_the_result() {
    let fixture = Fixture::new();
    let compiler_package = fixture.0.join("compiler-small-receipt");
    compiler_package::copy_to(&compiler_package);
    let command_source = compiler_package.join("package_command.truss");
    let command = fs::read_to_string(&command_source).unwrap();
    let initial = "let mutable receipt_capacity = PROOF_CACHE_MAX_BYTES";
    assert_eq!(command.matches(initial).count(), 1);
    fs::write(
        command_source,
        command.replace(initial, "let mutable receipt_capacity = 32"),
    )
    .unwrap();
    let compiler = fixture.0.join("small-receipt-compiler");
    fixture.bootstrap(&compiler_package, &compiler);

    let root = fixture.0.join("small-receipt");
    fs::create_dir(&root).unwrap();
    fs::write(root.join("package.truss"), "package \"small-receipt\" {}\n").unwrap();
    let program = b"\nfunction shifted(value: UInt32) -> UInt32\n\
        requires value <= 100\n\
        ensures to_natural(result) == to_natural(value) + 7\n\
        terminates { value + 7 }\n\
        function main() -> UInt8 { if shifted(5) == 12 { 0 } else { 1 } }\n";
    // Fill the initial source region exactly, so unused source capacity
    // cannot accidentally hide the intentionally tiny receipt reservation.
    let mut source = b"//".to_vec();
    source.resize(16 * 1024 - program.len(), b'x');
    source.extend_from_slice(program);
    assert_eq!(source.len(), 16 * 1024);
    fs::write(root.join("main.truss"), source).unwrap();
    succeed(package_command(&compiler, &root, "lock", &[]));
    succeed(package_command(&compiler, &root, "build", &[]));
    let output = root.join("build/aarch64-apple-darwin");
    let receipt = fs::read(output.join(".proof-cache")).unwrap();
    assert!(receipt.len() > 32);
    assert_eq!(
        Command::new(output.join("small-receipt"))
            .status()
            .unwrap()
            .code(),
        Some(0)
    );
    succeed(package_command(
        &compiler,
        &root,
        "check",
        &["--replay-only".as_ref()],
    ));
    succeed(package_command(
        Path::new(env!("CARGO_BIN_EXE_truss")),
        &root,
        "check",
        &[],
    ));
}
