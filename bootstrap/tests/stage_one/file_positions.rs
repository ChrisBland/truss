use super::*;

#[test]
fn both_compilers_use_positioned_file_io_and_sync() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("positioned-io");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "positioned-io" {
    requires Files from "truss/io/files" version "1.0.0"
    bind Files to provider "truss/io/files/local" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    fs::write(
        package.join("main.truss"),
        r#"
function exercise(file: &F.File) -> UInt8 imports F = Files effects { host_io, read(file) } {
    if F.open_error(file) != 0 { return 1 }
    match F.write_at(file, 2, &"xy") {
        Progress(count) => { if count != 2 { return 2 } },
        EndOfInput => { return 2 }, Interrupted => { return 2 }, Failed(_) => { return 2 },
    };
    let mutable window: [UInt8; 2] = [255; 2]
    match F.read_at(file, 2, &mutable window) {
        Progress(count) => { if count != 2 { return 3 } },
        EndOfInput => { return 3 }, Interrupted => { return 3 }, Failed(_) => { return 3 },
    };
    if window[0] != 'x' or window[1] != 'y' { return 4 }
    match F.read_at(file, 9223372036854775808, &mutable window) {
        Progress(_) => { return 5 }, EndOfInput => { return 5 }, Interrupted => { return 5 },
        Failed(_) => {},
    };
    if window[0] != 'x' or window[1] != 'y' { return 6 }
    match F.read(file, &mutable window) {
        Progress(count) => { if count != 2 { return 7 } },
        EndOfInput => { return 7 }, Interrupted => { return 7 }, Failed(_) => { return 7 },
    };
    if window[0] != 0 or window[1] != 0 { return 8 }
    match F.sync(file) {
        Synchronized => 0,
        SyncInterrupted => 9,
        SyncFailed(_) => 9,
    }
}

function main() -> UInt8 imports F = Files effects { host_io } {
    let path = "positioned-io.data\0"
    let file = F.create_new(&path, 384)
    let status = exercise(&file)
    let closed = F.close(file)
    if status != 0 or closed == false {
        F.remove(&path);
        return if status == 0 { 10 } else { status }
    }
    let reopened = F.open_update(&path)
    let length = match F.regular_length(&reopened) {
        Regular(size) => size,
        LengthUnavailable => 0,
    }
    let duplicate = F.create_new(&path, 384)
    let rejected = F.open_error(&duplicate) != 0
    let duplicate_closed = F.close(duplicate)
    let shortened = match F.resize(&reopened, 3) {
        Resized => true,
        ResizeInterrupted => false,
        ResizeFailed(_) => false,
    }
    let after = match F.regular_length(&reopened) {
        Regular(size) => size,
        LengthUnavailable => 0,
    }
    let closed_again = F.close(reopened)
    let removed = F.remove(&path)
    if length == 4 and rejected and duplicate_closed and shortened and after == 3
        and closed_again and removed { 0 } else { 11 }
}
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for (name, compiler) in [
        ("files-rust", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("files-truss", stage_one.as_path()),
    ] {
        let image = fixture.0.join(name);
        succeed(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image)
                .output()
                .unwrap(),
        );
        succeed(Command::new(&image).current_dir(&package).output().unwrap());
        if compiler == stage_one {
            let report = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            for premise in [
                "darwin.libSystem.pread.exclusive-byte-span.v1",
                "darwin.libSystem.pwrite.shared-byte-span.v1",
                "darwin.libSystem.fsync.file-data-and-metadata.v1",
                "darwin.libSystem.ftruncate.regular-file-length.v1",
            ] {
                assert!(report.contains(premise), "{report}");
            }
        }
    }
}
