use super::*;
use std::fmt::Write;

fn invoke(compiler: &Path, package: &Path, arguments: &[&str]) -> Output {
    process_support::bounded_output_for(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(package)
            .args(arguments),
        std::time::Duration::from_secs(20),
    )
}

#[test]
fn records_in_local_storage_can_exceed_the_register_argument_count() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("wide-local");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"wide-local\" {}").unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
record Wide {
    a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8,
    f: UInt8, g: UInt8, h: UInt8, i: UInt8,
}
record Outer { first: UInt8, nested: Wide, last: UInt8 }

function last(value: &Outer) -> UInt8 effects { read(value) }
    ensures result == value.nested.i
{
    let copy = value.nested
    copy.i
}

function update(value: &mutable Wide) -> () effects { write(value) } {
    value.i = 37
}

function main() -> UInt8 {
    let original = Wide { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: 9 }
    let mutable copy = Outer { first: 11, nested: original, last: 13 }
    update(&mutable copy.nested)
    if original.a != 1 or original.i != 9 or copy.nested.h != 8
        or copy.first != 11 or copy.last != 13
    { return 1 }
    last(&copy)
}
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for (stage, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        succeed(invoke(compiler, &package, &["check"]));
        succeed(invoke(compiler, &package, &["build"]));
        succeed(invoke(compiler, &package, &["check", "--replay-only"]));
        let run = invoke(compiler, &package, &["run"]);
        assert_eq!(run.status.code(), Some(37), "{stage}: {run:?}");
    }
}

#[test]
fn local_aggregate_extent_accepts_fifteen_and_rejects_sixteen_words() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("wide-layout-boundary");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"wide-layout-boundary\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = r#"
record Wide { prefix: UInt8, data: [UInt8; 112] }
enum Tag {
    Empty,
    Data(UInt8, UInt8, UInt8, UInt8, UInt8, UInt8, UInt8,
        UInt8, UInt8, UInt8, UInt8, UInt8, UInt8, UInt8),
}

function fill(value: &mutable Wide) -> () effects { read(value), write(value) } {
    value.data = [7; 112]
    value.data[111] = 23
}

function main() -> UInt8 {
    let mutable value = Wide { prefix: 17, data: [0; 112] }
    fill(&mutable value)
    let packed: Tag = Data(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)
    let last: UInt8 = match packed {
        Empty => 0,
        Data(_, _, _, _, _, _, _, _, _, _, _, _, _, item) => item,
    }
    if value.prefix == 17 and value.data[0] == 7 and value.data[111] == 23 and last == 14 { 0 } else { 1 }
}
"#;
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        succeed(invoke(compiler, &package, &["run"]));
    }

    fs::write(
        &entry,
        "record Wide { prefix: UInt8, data: [UInt8; 113] }\nfunction main() -> UInt8 { 0 }",
    )
    .unwrap();
    for compiler in compilers {
        let checked = invoke(compiler, &package, &["check"]);
        assert_rejected(&checked, &["aggregate layout"]);
    }
}

#[test]
fn both_compilers_move_owners_in_wide_local_tagged_payloads() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("wide-tagged-owner");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "wide-tagged-owner" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let entry = package.join("main.truss");
    let source = r#"
record Wide {
    a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8,
    f: UInt8, g: UInt8, h: UInt8, i: UInt8,
}
record Lease { prefix: Wide, region: ByteRegion }
enum Fault { Missing }
enum Envelope { Held(Result<Lease, Fault>), Empty }

function main() -> UInt8 imports H = Memory effects { host_io } {
    let prefix = Wide { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: 9 }
    let owner = Lease { prefix: prefix, region: H.reserve(17) }
    let inner: Result<Lease, Fault> = Success(owner)
    let envelope: Envelope = Held(inner)
    match envelope {
        Held(result) => match result {
            Success(payload) => {
                let region = payload.region
                let len = region.len
                H.release(region)
                if len == 17 and payload.prefix.i == 9 { 0 } else { 1 }
            },
            Error(_) => 2,
        },
        Empty => 3,
    }
}
"#;
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        succeed(invoke(compiler, &package, &["run"]));
    }

    fs::write(
        &entry,
        source.replace(
            "H.release(region)",
            "H.release(region); H.release(payload.region)",
        ),
    )
    .unwrap();
    for compiler in compilers {
        let rejected = invoke(compiler, &package, &["check"]);
        assert_rejected(&rejected, &["move"]);
    }
}

#[test]
fn both_compilers_resolve_long_layout_chains_and_check_generic_cycles() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("layout-dependency-graph");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"layout-dependency-graph\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let count = 4_096;
    let mut source = String::new();
    for id in 0..count - 1 {
        writeln!(source, "record Item{id} {{ value: Item{} }}", id + 1).unwrap();
    }
    let leaf = format!("record Item{} {{ value: UInt8 }}", count - 1);
    writeln!(source, "{leaf}").unwrap();
    writeln!(
        source,
        "function main() -> UInt8 {{ let leaf = Item{} {{ value: 17 }}; if leaf.value == 17 {{ 0 }} else {{ 1 }} }}",
        count - 1
    )
    .unwrap();
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in compilers {
        succeed(invoke(compiler, &package, &["run"]));
    }

    fs::write(
        &entry,
        source.replace(
            &leaf,
            &format!("record Item{} {{ value: Item0 }}", count - 1),
        ),
    )
    .unwrap();
    for compiler in compilers {
        let rejected = invoke(compiler, &package, &["check"]);
        assert_rejected(&rejected, &["recursive", "layout"]);
    }

    let finite = r#"
const Count: UnsignedWord = 1
record Count { value: ArrayCarrier }
record ArrayCarrier { bytes: [UInt8; Count] }
record B { A: UInt8 }
record A { B: UInt8 }
record Phantom<Element> { marker: UInt8 }
record Box<Element> { value: Element }
record Unused<Element> { value: Unused<Option<Element>> }
function main() -> UInt8 {
    let phantom: Phantom<Phantom<UInt8>> = Phantom { marker: 17 }
    let nested: Box<Box<UInt8>> = Box { value: Box { value: 23 } }
    if phantom.marker == 17 and nested.value.value == 23 { 0 } else { 1 }
}
"#;
    fs::write(&entry, finite).unwrap();
    for compiler in compilers {
        succeed(invoke(compiler, &package, &["run"]));
    }

    let (declarations, _) = finite.split_once("function main()").unwrap();
    fs::write(
        &entry,
        format!(
            "{declarations}\nfunction bad(value: Unused<UInt8>) -> UInt8 {{ 0 }}\nfunction main() -> UInt8 {{ 0 }}\n"
        ),
    )
    .unwrap();
    for compiler in compilers {
        let rejected = invoke(compiler, &package, &["check"]);
        assert_rejected(&rejected, &["recursive", "layout"]);
    }
}
