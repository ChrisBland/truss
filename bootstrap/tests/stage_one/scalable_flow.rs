use super::*;
use std::fmt::Write;

fn invoke(compiler: &Path, package: &Path, command: &str) -> Output {
    bounded_output(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(package)
            .arg(command),
    )
}

#[test]
fn both_compilers_check_large_terminating_graphs_and_reject_cycles() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("large-call-graph");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"large-call-graph\" {}\n",
    )
    .unwrap();

    // Exceed the old 1,536-function limit. A chain also exercises every
    // decrement and ready-queue transition in the termination checker.
    let count = 1_600;
    let mut source = String::new();
    for id in 0..count - 1 {
        writeln!(
            source,
            "function f{id}() -> UInt8 terminates {{ f{}() }}",
            id + 1
        )
        .unwrap();
    }
    let last = format!("function f{}() -> UInt8 terminates {{ 7 }}", count - 1);
    writeln!(source, "{last}").unwrap();
    writeln!(
        source,
        "function main() -> UInt8 {{ if f0() == 7 {{ 0 }} else {{ 1 }} }}"
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        succeed(invoke(compiler, &package, "run"));
    }

    let cycle = source.replace(
        &last,
        &format!("function f{}() -> UInt8 terminates {{ f0() }}", count - 1),
    );
    fs::write(entry, cycle).unwrap();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        let output = invoke(compiler, &package, "check");
        assert_rejected(&output, &["termination"]);
    }
}

#[test]
fn both_compilers_check_more_than_512_live_owners_and_reject_a_leak() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("many-live-owners");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "many-live-owners" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}

"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);

    // Zero-capacity owners exercise initialization and discharge without
    // depending on successful host memory mappings.
    let count = 520;
    let mut source =
        String::from("function main() -> UInt8 imports H = Memory effects { host_io } {\n");
    for id in 0..count {
        writeln!(source, "let owner{id} = H.reserve(0)").unwrap();
        writeln!(source, "defer H.release(owner{id})").unwrap();
    }
    source.push_str("0\n}\n");
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        succeed(invoke(compiler, &package, "run"));
    }

    fs::write(
        entry,
        source.replace(&format!("defer H.release(owner{})\n", count - 1), ""),
    )
    .unwrap();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        let output = invoke(compiler, &package, "check");
        assert_rejected(&output, &["released", "resource"]);
    }
}

#[test]
fn both_compilers_check_ownership_across_more_than_4096_branches() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("large-owned-control-flow");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "large-owned-control-flow" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}
"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);

    // Every branch adds a second ownership-flow successor before its
    // ordinary fallthrough reaches that same successor. The old fixed
    // pending stack exhausted after 4,096 such branches in one function.
    let count = 5_000;
    let mut source = String::from(
        "function exercise(enabled: Bool) -> UnsignedWord imports H = Memory effects { host_io } {\n\
         let owner = H.reserve(0)\n\
         defer H.release(owner)\n\
         let mutable total: UnsignedWord = 0\n",
    );
    for _ in 0..count {
        source.push_str("if enabled { total = wrapping_add(total, UnsignedWord(1)) };\n");
    }
    source.push_str("total\n}\n");
    writeln!(
        source,
        "function main() -> UInt8 effects {{ host_io }} {{ if exercise(false) == 0 and exercise(true) == {count} {{ 0 }} else {{ 1 }} }}"
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        succeed(invoke(compiler, &package, "run"));
    }
}
