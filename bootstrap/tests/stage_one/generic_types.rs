use super::*;

const SOURCE: &str = r#"
record Pair<First, Second> { first: First, second: Second }
record Envelope<Element> { data: Pair<Element, Bool> }

function select<Element>(first: Element, second: Element, keep: Bool) -> Element {
    let retained: Element = first
    if keep { retained } else { second }
}

function decrement<Number>(value: Number) -> Number
    requires value > 0
    ensures result == value - 1
    terminates
{
    value - Number(1)
}

function first(packet: &Envelope<UInt8>) -> UInt8 effects { read(packet) } {
    select<UInt8>(packet.data.first, 0, true)
}

function main() -> UInt8 {
    let x: Envelope<UInt8> = Envelope { data: Pair { first: 47, second: true } }
    let y: Pair<Bool, UInt16> = Pair { first: true, second: 260 }
    let retained = select<Bool>(y.first, false, true)
    let select: UInt8 = 1
    if select < 3 and 2 > (0) and first(&x) == 47 and retained and y.second == 260
        and decrement<UInt16>(41) == 40 { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_specialize_generic_values_and_check_instantiated_contracts() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("generic-types");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"generic-types\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    for (index, compiler) in [c0, &stage_one].into_iter().enumerate() {
        let image = fixture.0.join(format!("generic-types-{index}"));
        succeed(
            Command::new(compiler)
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image)
                .output()
                .unwrap(),
        );
        succeed(Command::new(image).output().unwrap());
    }

    for invalid in [
        SOURCE.replace("Envelope<UInt8> = Envelope", "Envelope<UInt16> = Envelope"),
        SOURCE.replace("Pair<Bool, UInt16> =", "Pair<Bool> ="),
        SOURCE.replace("Pair<Bool, UInt16> =", "Pair ="),
        SOURCE.replace("data: Pair<Element, Bool>", "data: Envelope<Element>"),
        SOURCE.replace("Pair<First, Second>", "Pair<First, First>"),
        SOURCE.replace("select<Bool>(y.first", "select<UInt16>(y.first"),
        SOURCE.replace("decrement<UInt16>(41)", "decrement<UInt16>(0)"),
    ] {
        fs::write(&entry, invalid).unwrap();
        for compiler in [c0, &stage_one] {
            let rejected = Command::new(compiler)
                .current_dir(&package)
                .arg("check")
                .output()
                .unwrap();
            assert!(!rejected.status.success(), "{rejected:?}");
        }
    }
}

#[test]
fn both_compilers_parse_unused_generic_signatures_and_bodies() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("unused-generic");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"unused-generic\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = r#"
function unused<Element>(value: Element, other: Option<Element>) -> Element
    effects { }
    ensures if true { true } else if false { false } else { true }
{
    let mutable result: Element = value
    while false invariant true { result = value }
    proof { assert true }
    match other { Some(element) => { return element }, None => result }
}
function main() -> UInt8 { 0 }
"#;
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    for (source, accepted) in [
        (source.to_owned(), true),
        (source.replace("value: Element,", "value,"), false),
        (source.replace("Option<Element>", "Option<>"), false),
        (source.replace("-> Element", "Element"), false),
        (
            source.replace("effects { }", "effects { read(value }"),
            false,
        ),
        (
            source.replace("result: Element = value", "result: Element ="),
            false,
        ),
        (source.replace("Some(element) =>", "Some(element)"), false),
    ] {
        fs::write(&entry, &source).unwrap();
        for compiler in [c0, stage_one.as_path()] {
            let output = Command::new(compiler)
                .current_dir(&package)
                .arg("check")
                .output()
                .unwrap();
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.success(),
                accepted,
                "{compiler:?}: {diagnostic}\n{source}"
            );
        }
    }
}

const OWNED_GENERIC_SOURCE: &str = r#"
record Envelope<Value> { data: Value, header: UInt8 }
record Parcel<Value> { inner: Envelope<Value>, marker: UInt16 }

external function map(capacity: UnsignedWord) -> ByteRegion effects { host_io } = "memory_map"
external function unmap(owner: ByteRegion) -> () effects { host_io } = "memory_unmap"

function keep<Value>(value: Value) -> Value {
    let retained: Value = value
    retained
}

function wrap<Value>(value: Value) -> Parcel<Value> {
    Parcel { inner: Envelope { data: value, header: 19 }, marker: 773 }
}

function read(bytes: &Slice<UInt8>) -> UInt8 effects { read(bytes) } { bytes[0] }
function write(bytes: &mutable Slice<UInt8>) -> () effects { write(bytes) } { bytes[0] = 85 }

function main() -> UInt8 effects { host_io } {
    let mutable region = map(1)
    if region.len != 1 { unmap(region); return 1 }
    write(&mutable region)
    let parcel = keep<Parcel<ByteRegion>>(wrap<ByteRegion>(region))
    let owner = keep<ByteRegion>(parcel.inner.data)
    let valid = parcel.inner.header == 19 and parcel.marker == 773 and read(&owner) == 85
    unmap(owner)
    match allocate<UInt8>(0) {
        Success(storage) => release_storage(keep<Storage<UInt8>>(storage)),
        Error(_) => { return 2 },
    }
    if valid { 0 } else { 3 }
}
"#;

#[test]
fn both_compilers_specialize_owned_generics_and_reject_invalid_moves() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("owned-generics");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"owned-generics\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, OWNED_GENERIC_SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    succeed(provider_cli(&package, "build", &[]));
    let image = package.join("build/aarch64-apple-darwin/owned-generics");
    succeed(fixture.compile(&image, &[]));
    let stage_one_action = |action: &str| {
        Command::new(&stage_one)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .output()
            .unwrap()
    };
    succeed(stage_one_action("build"));
    succeed(fixture.compile(&image, &[]));

    for (before, after, diagnostic) in [
        ("    retained\n", "    value\n", "uninitialized"),
        (
            "    let owner = keep<ByteRegion>(parcel.inner.data)",
            "    let owner = keep<ByteRegion>(parcel.inner.data)\n    let duplicate = keep<ByteRegion>(parcel.inner.data)",
            "owned field may have already moved",
        ),
        (
            "read(&owner) == 85",
            "read(keep<&Slice<UInt8>>(&owner)) == 85",
            "type arguments must be by-value types",
        ),
    ] {
        assert!(OWNED_GENERIC_SOURCE.contains(before), "{before}");
        fs::write(&entry, OWNED_GENERIC_SOURCE.replace(before, after)).unwrap();
        let result = provider_cli(&package, "check", &[]);
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && stderr.contains(diagnostic),
            "{stderr}"
        );
        let rejected = stage_one_action("check");
        assert!(
            !rejected.status.success(),
            "C1 accepted {after}: {rejected:?}"
        );
    }
}
