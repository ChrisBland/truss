use super::*;

fn memory_package(fixture: &Fixture) -> PathBuf {
    let package = fixture.0.join("move-only");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "move-only" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    package
}

#[test]
fn both_compilers_move_owned_record_fields_and_result_payloads() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = memory_package(&fixture);
    let entry = package.join("main.truss");
    let source = r#"
record Metadata { code: UInt8 }
record Lease { memory: ByteRegion, metadata: Metadata }
record Batch { first: Lease, second: Lease }
enum Fault { Exhausted }

function enter(size: UnsignedWord) -> Result<Lease, Fault> imports H = Memory effects { host_io } {
    let region = H.reserve(size)
    if region.len != size {
        H.release(region)
        return Error(Exhausted)
    }
    Success(Lease { memory: region, metadata: Metadata { code: 17 } })
}

function consume_batch(batch: Batch) -> UInt8 imports H = Memory effects { host_io } {
    let first = batch.first
    let memory = first.memory
    let first_code = first.metadata.code
    H.release(memory)
    let second = batch.second
    let second_memory = second.memory
    H.release(second_memory)
    if first_code == 17 and second.metadata.code == 23 { 0 } else { 2 }
}

function main() -> UInt8 imports H = Memory effects { host_io } {
    match enter(13) {
        Success(first) => {
            let second = Lease { memory: H.reserve(21), metadata: Metadata { code: 23 } }
            consume_batch(Batch { first: first, second: second })
        },
        Error(_) => 1,
    }
}
"#;
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let invoke = |compiler: &Path, action: &str| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .output()
            .unwrap()
    };
    for compiler in compilers {
        succeed(invoke(compiler, "run"));
    }

    for (name, invalid) in [
        (
            "abandoned field",
            source.replace("    H.release(second_memory)", ""),
        ),
        (
            "second field move",
            source.replace(
                "H.release(memory)",
                "H.release(memory); H.release(first.memory)",
            ),
        ),
        (
            "discarded payload",
            source
                .replace("Success(first) => {", "Success(_) => {")
                .replace(
                    "consume_batch(Batch { first: first, second: second })",
                    "H.release(second.memory); 0",
                ),
        ),
    ] {
        assert_ne!(source, invalid);
        fs::write(&entry, invalid).unwrap();
        for compiler in compilers {
            let result = invoke(compiler, "check");
            assert!(
                !result.status.success(),
                "{} allowed {name}",
                compiler.display()
            );
        }
    }
}

#[test]
fn both_compilers_preserve_proofs_through_owned_records_and_tags() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = memory_package(&fixture);
    let entry = package.join("main.truss");
    let source = r#"
record Lease { memory: ByteRegion, marker: UInt8 }
enum Fault { Exhausted }

function round_trip(input: ByteRegion) -> ByteRegion imports H = Memory effects { host_io }
    ensures result.len == old(input.len) and same_bytes(result, 0, old(input), 0, result.len)
{
    let lease = Lease { memory: input, marker: 7 }
    let result: Result<Lease, Fault> = Success(lease)
    match result {
        Success(found) => found.memory,
        Error(_) => H.reserve(0),
    }
}
function main() -> UInt8 { 0 }
"#;
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let check = |compiler: &Path| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg("check")
            .output()
            .unwrap()
    };
    for compiler in compilers {
        succeed(check(compiler));
    }

    let replacement = source
        .replace("    let lease", "    let len = input.len\n    let lease")
        .replace(
            "Success(found) => found.memory",
            "Success(found) => { H.release(found.memory); H.reserve(len) }",
        );
    let early_return = r#"
record Lease { memory: ByteRegion, marker: UInt8 }
enum Fault { Exhausted }

function wrap(input: ByteRegion, stop: Bool) -> Result<Lease, Fault> {
    Success(Lease {
        memory: input,
        marker: if stop { return Error(Exhausted) } else { 7 },
    })
}
function main() -> UInt8 { 0 }
"#;
    for (invalid, diagnostic) in [
        (replacement.as_str(), "source verification failed"),
        (early_return, "discard"),
    ] {
        fs::write(&entry, invalid).unwrap();
        for compiler in compilers {
            let output = check(compiler);
            assert!(
                !output.status.success(),
                "{} accepted {invalid}",
                compiler.display()
            );
            assert!(
                String::from_utf8_lossy(&output.stderr).contains(diagnostic),
                "{output:?}"
            );
        }
    }
}
