use super::*;

const MAPPING: &str = r#"
external function reserve(size: UnsignedWord) -> ByteRegion effects { host_io } = "memory_map";
external function release(owner: ByteRegion) -> () effects { host_io } = "memory_unmap";
"#;

#[test]
fn both_compilers_map_borrow_and_release_a_runtime_sized_region() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("byte-region");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"byte-region\" {}").unwrap();
    let source = format!(
        "{MAPPING}{}",
        r#"
function write_end(bytes: &mutable Slice<UInt8>) -> () effects { write(bytes) } {
    bytes[bytes.len - 1] = 79
}
function read_end(bytes: &Slice<UInt8>) -> UInt8 effects { read(bytes) } {
    bytes[bytes.len - 1]
}
function replace(owner: ByteRegion, size: UnsignedWord) -> ByteRegion effects { host_io } {
    release(owner)
    reserve(size)
}
function main() -> UInt8 effects { host_io } {
    let mutable bytes = reserve(16385)
    if bytes.len != 16385 { release(bytes); return 1 }
    if read_end(&bytes) != 0 { release(bytes); return 2 }
    write_end(&mutable bytes[16384..16385])
    if read_end(&bytes) != 79 { release(bytes); return 3 }
    bytes = replace(bytes, 18446744073709551615)
    let failed_len = bytes.len
    release(bytes)
    let empty = reserve(0)
    let empty_len = empty.len
    release(empty)
    if failed_len == 0 and empty_len == 0 { 0 } else { 4 }
}
"#
    );
    fs::write(package.join("main.truss"), source).unwrap();
    for (label, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        let invoke = |args: &[&OsStr]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        succeed(invoke(&["lock".as_ref()]));
        let image = fixture.0.join(label);
        succeed(invoke(&[
            "build".as_ref(),
            "-o".as_ref(),
            image.as_os_str(),
        ]));
        succeed(bounded_output(&mut Command::new(image)));
    }
}

#[test]
fn both_compilers_reject_discarded_or_reused_byte_regions() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("region-ownership");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"region-ownership\" {}",
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for body in [
        "let bytes = reserve(8); 0",
        "reserve(8); 0",
        "let mutable bytes = reserve(8); bytes = reserve(16); release(bytes); 0",
        "let bytes = reserve(8); release(bytes); release(bytes); 0",
        "let bytes = reserve(8); if bytes.len == 8 { return 0 }; release(bytes); 0",
        "let bytes = reserve(8); let mutable i: UnsignedWord = 0; while i < 2 { let leaked = reserve(i); i = i + 1 }; release(bytes); 0",
        "let bytes = reserve(8); release_with_status(bytes, if bytes_available() { return 0 } else { 1 })",
        "release_with_status(reserve(8), if bytes_available() { return 0 } else { 1 })",
    ] {
        let source = format!(
            "{MAPPING}\n\
             function release_with_status(owner: ByteRegion, status: UInt8) -> UInt8 effects {{ host_io }} {{ release(owner); status }}\n\
             function bytes_available() -> Bool {{ true }}\n\
             function main() -> UInt8 effects {{ host_io }} {{ {body} }}\n"
        );
        fs::write(package.join("main.truss"), source).unwrap();
        for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
            let output = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
            assert_rejected(
                &output,
                &[
                    "owned",
                    "resource",
                    "released",
                    "move",
                    "captured",
                    "discard",
                    "uninitialized",
                    "byte region",
                    "ownership",
                ],
            );
        }
    }
}

#[test]
fn standalone_compiler_grows_source_storage_past_former_limits() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let ordinary =
        b"function retained() -> UInt8 { 37 }\nfunction main() -> UInt8 { retained() }\n";
    let reference = succeed(fixture.compile(&compiler, ordinary));
    let mut source = b"function retained() -> UInt8 { 37 }\n//".to_vec();
    source.resize(700_000, b'x');
    source.extend_from_slice(b"\nfunction main() -> UInt8 { retained() }\n");
    let bytes = succeed(fixture.compile(&compiler, &source));
    assert_eq!(bytes, reference);
    let image = fixture.save_executable(&bytes, "grown-source");
    assert_eq!(Command::new(image).status().unwrap().code(), Some(37));

    source.extend_from_slice(b"//");
    source.resize(4 * 1024 * 1024, b'x');
    let bytes = succeed(fixture.compile(&compiler, &source));
    assert_eq!(bytes, reference);
    let image = fixture.save_executable(&bytes, "full-source");
    assert_eq!(Command::new(image).status().unwrap().code(), Some(37));

    source.resize(8 * 1024 * 1024 + 17, b'x');
    let bytes = succeed(fixture.compile(&compiler, &source));
    assert_eq!(bytes, reference);
    let image = fixture.save_executable(&bytes, "larger-source");
    assert_eq!(Command::new(image).status().unwrap().code(), Some(37));

    // Read through the grown buffer rather than silently truncating the tail.
    source.extend_from_slice(b"\nfunction malformed(");
    let rejected = fixture.compile(&compiler, &source);
    assert_rejected(&rejected, &["expected", "invalid"]);
    assert!(rejected.stdout.is_empty());
}

#[test]
fn both_compilers_check_a_client_proof_of_grow_preservation() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("prefix-preservation");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "prefix-preservation" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    fs::write(
        package.join("main.truss"),
        r#"
function grow_prefix(owner: ByteRegion, used: UnsignedWord, requested: UnsignedWord) -> ByteRegion
    imports Heap = Memory effects { host_io }
    requires used <= owner.len
    ensures same_bytes(result, 0, old(owner), 0, used)
{
    Heap.grow(owner, used, requested)
}

function main() -> UInt8 { 0 }
"#,
    )
    .unwrap();
    let check = |success| {
        succeed(provider_cli(&package, "lock", &[]));
        for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
            let output = bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .arg("check"),
            );
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.success(),
                success,
                "{compiler:?}: {diagnostic}"
            );
            if !success {
                assert!(
                    diagnostic.contains("source verification")
                        || diagnostic.contains("stale or malformed evidence for grow")
                        || diagnostic.contains("stale package.proof or incomplete coverage"),
                    "{diagnostic}"
                );
            }
        }
    };
    check(true);

    let provider =
        package.join("packages/truss/memory/regions/system/1.0.0/macos/darwin_memory.truss");
    let source = fs::read_to_string(&provider).unwrap();
    let copy = "Byte.copy(destination, 0, source, 0, used)";
    assert_eq!(source.matches(copy).count(), 1);
    fs::write(
        provider,
        source.replace(
            copy,
            "Byte.copy(destination, 0, source, 0, if used == 0 { 0 } else { used - 1 })",
        ),
    )
    .unwrap();
    check(false);
}

#[test]
fn both_compilers_reject_current_postconditions_about_a_released_region() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("owner-postconditions");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "owner-postconditions" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let source = r#"
function release(owner: ByteRegion, early: Bool) -> ()
    imports Heap = Memory effects { host_io }
    ensures same_bytes(old(owner), 0, old(owner), 0, old(owner.len))
{
    if early {
        Heap.release(owner);
        return;
    }
    Heap.release(owner)
}
function main() -> UInt8 { 0 }
"#;
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for (source, accepted) in [
        (source.to_owned(), true),
        (
            source.replace("same_bytes(old(owner)", "same_bytes(owner"),
            false,
        ),
        (
            source.replace(
                "same_bytes(old(owner), 0, old(owner), 0, old(owner.len))",
                "owner.len == old(owner.len)",
            ),
            false,
        ),
    ] {
        fs::write(&entry, source).unwrap();
        for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
            let output = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.success(),
                accepted,
                "{compiler:?}: {diagnostic}"
            );
        }
    }
}
