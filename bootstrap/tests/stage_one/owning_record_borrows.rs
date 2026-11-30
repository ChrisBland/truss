use super::*;

#[test]
fn both_compilers_borrow_live_copyable_fields_of_owning_records() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("owning-record-borrows");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "owning-record-borrows" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let entry = package.join("main.truss");
    let source = r#"
record Info { tag: UInt8, data: [UInt8; 3] }
record Branch { info: Info, owner: ByteRegion }
record Envelope { branch: Branch, sibling: ByteRegion, marker: Info }

function read(value: &Info) -> UInt8 effects { read(value) }
    ensures result == value.tag
    terminates
{
    value.tag
}

function update(value: &mutable Info, source: &Info) -> ()
    effects { write(value), read(source) }
    ensures value.tag == source.tag
    terminates
{
    value.tag = source.tag
}

function touch(data: &mutable Slice<UInt8>) -> () effects { write(data) } {
    data[1] = 41
}

function main() -> UInt8 imports H = Memory effects { host_io } {
    let mutable item = Envelope {
        branch: Branch { info: Info { tag: 19, data: [0; 3] }, owner: H.reserve(1) },
        sibling: H.reserve(1),
        marker: Info { tag: 37, data: [7; 3] },
    }
    let before = read(&item.branch.info)
    let sibling = item.sibling
    H.release(sibling)
    update(&mutable item.branch.info, &item.marker)
    touch(&mutable item.branch.info.data)
    let after = read(&item.branch.info)
    let data = item.branch.info.data[1]
    H.release(item.branch.owner)
    if before == 19 and after == 37 and data == 41 and read(&item.marker) == 37 { 0 } else { 1 }
}
"#;
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let invoke = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for compiler in compilers {
        succeed(invoke(compiler, &["build"]));
        succeed(invoke(compiler, &["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/owning-record-borrows");
        succeed(bounded_output(&mut Command::new(image)));
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    let release = "    H.release(item.branch.owner)";
    for (invalid, diagnostics) in [
        (
            source.replace(
                "update(&mutable item.branch.info, &item.marker)",
                "update(&mutable item.branch.info, &item.branch.info)",
            ),
            &["exclusive borrow", "conflicting borrow"][..],
        ),
        (
            source.replace(
                release,
                "    let moved = item.branch\n    H.release(moved.owner)\n    read(&item.branch.info);",
            ),
            &["after a move"][..],
        ),
        (
            source.replace("-> UInt8 effects { read(value) }", "-> UInt8"),
            &["undeclared effect", "read effect"][..],
        ),
        (
            source.replace("let mutable item", "let item"),
            &["mutable record", "conflicting borrow"][..],
        ),
        (
            source.replace("read(&item.branch.info)", "read(&item)"),
            &["copyable field"][..],
        ),
    ] {
        assert_ne!(invalid, source);
        fs::write(&entry, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(&invoke(compiler, &["check"]), diagnostics);
        }
    }
}
