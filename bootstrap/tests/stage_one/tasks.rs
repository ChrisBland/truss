use super::*;

const MANIFEST: &str = r#"
package "scoped-tasks" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}
"#;

const APPLICATION: &str = r#"
record Parcel { content: ByteRegion, marker: UInt8 }

function fill(view: &mutable Slice<UInt8>, value: UInt8) -> ()
    effects { write(view) } requires view.len > 0 terminates
{
    view[0] = value
}

function peek(view: &Slice<UInt8>) -> UInt8 effects { read(view) } {
    if view.len > 0 { view[0] } else { 0 }
}

function stamp(input: Parcel) -> Parcel terminates {
    let mutable content = input.content
    let marker = input.marker
    if content.len > 0 { fill(&mutable content, marker) }
    Parcel { content: content, marker: marker }
}

function unit(value: UInt16) -> () terminates {
    let marker = wrapping_add(value, UInt16(1))
}

function exercise() -> UInt8 imports Storage = Memory effects { host_io } {
    let first_launch = spawn(stamp, Parcel { content: Storage.reserve(4), marker: 17 })
    let second_launch = spawn(stamp, Parcel { content: Storage.reserve(5), marker: 31 })
    let first = match first_launch {
        Success(task) => join(task),
        Error(original) => original,
    }
    let second = match second_launch {
        Success(task) => join(task),
        Error(original) => original,
    }
    let one = first.content
    let two = second.content
    defer Storage.release(one)
    defer Storage.release(two)
    if first.marker != 17 or second.marker != 31 { return 1 }
    if one.len != 4 or two.len != 5 { return 2 }
    if peek(&one) != 17 or peek(&two) != 31 { return 3 }
    match spawn(unit, UInt16(234)) {
        Success(task) => { defer join(task); return 0 },
        Error(_) => 4,
    }
}

function main() -> UInt8 effects { host_io } { exercise() }
"#;

fn invoke(compiler: &Path, package: &Path, args: &[&str]) -> Output {
    Command::new(compiler)
        .env("PATH", "/nonexistent")
        .current_dir(package)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn both_compilers_transfer_owned_inputs_through_scoped_tasks() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("tasks");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    let source = package.join("main.truss");
    fs::write(&source, APPLICATION).unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let image = package.join("build/aarch64-apple-darwin/scoped-tasks");
    for compiler in compilers {
        succeed(invoke(compiler, &package, &["build"]));
        succeed(invoke(compiler, &package, &["check", "--replay-only"]));
        for _ in 0..16 {
            succeed(Command::new(&image).output().unwrap());
        }
        if compiler == stage_one {
            let report = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            assert!(
                report.contains("verified 8 linked host ABI adapters"),
                "{report}"
            );
            for premise in [
                "pthread_create.scoped-view",
                "pthread_join.visibility",
                "mmap.zeroed-private-byte-region",
                "munmap.owned-byte-region",
            ] {
                assert!(report.contains(premise), "{report}");
            }
        }
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    for rejected in [
        APPLICATION.replace(
            "Success(task) => { defer join(task); return 0 }",
            "Success(_) => 0",
        ),
        APPLICATION.replace(
            "Success(task) => { defer join(task); return 0 }",
            "Success(task) => { join(task); join(task); 0 }",
        ),
        APPLICATION.replace(
            "function stamp(input: Parcel) -> Parcel terminates",
            "function stamp(input: Parcel) -> Parcel",
        ),
        APPLICATION.replace(
            "Success(task) => join(task),",
            "Success(task) => { defer join(task); join(task) },",
        ),
    ] {
        fs::write(&source, rejected).unwrap();
        for compiler in compilers {
            let output = invoke(compiler, &package, &["check"]);
            assert!(
                !output.status.success(),
                "{} accepted an invalid task use",
                compiler.display()
            );
        }
    }
}

const CANCELLATION: &str = r#"
function count_down(limit: UnsignedWord, token: &Cancellation) -> UnsignedWord
    effects { read(token) } terminates
{
    let mutable remaining = limit
    while remaining > 0 invariant remaining <= limit decreases remaining {
        if cancellation_requested(token) { return remaining }
        remaining = remaining - 1
    }
    0
}

function main() -> UInt8 effects { host_io } {
    match spawn(count_down, UnsignedWord(12)) {
        Success(task) => { if join(task) != 0 { return 1 } },
        Error(_) => { return 2 },
    };
    match spawn(count_down, UnsignedWord(100000000)) {
        Success(task) => {
            request_cancellation(task)
            request_cancellation(task)
            if join(task) == 0 { 3 } else { 0 }
        },
        Error(_) => 4,
    }
}
"#;

#[test]
fn both_compilers_publish_and_observe_cooperative_cancellation() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("cancellation");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"cancellation\" {}\n",
    )
    .unwrap();
    let source = package.join("main.truss");
    fs::write(&source, CANCELLATION).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let image = package.join("build/aarch64-apple-darwin/cancellation");
    for compiler in compilers {
        succeed(invoke(compiler, &package, &["build"]));
        succeed(invoke(compiler, &package, &["check", "--replay-only"]));
        let mut observed = false;
        for _ in 0..5 {
            let output = Command::new(&image).output().unwrap();
            if output.status.success() {
                observed = true;
                break;
            }
            // Completion before the request is a permitted scheduling outcome.
            assert_eq!(output.status.code(), Some(3), "{output:?}");
        }
        assert!(observed, "worker never observed a cancellation request");
        if compiler == stage_one {
            succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            ));
        }
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    for invalid in [
        CANCELLATION.replace("effects { read(token) } ", ""),
        CANCELLATION.replace(
            "            request_cancellation(task)",
            "            join(task); request_cancellation(task)",
        ),
    ] {
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            let output = invoke(compiler, &package, &["check"]);
            assert!(
                !output.status.success(),
                "{} accepted an invalid cancellation use",
                compiler.display()
            );
        }
    }
}
