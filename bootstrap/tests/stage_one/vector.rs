use super::*;

#[test]
fn both_compilers_preserve_nested_owners_and_order_through_vector_growth() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("vector");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "vector" {
    requires Vec from "truss/collections/vec" version "1.0.0"
    bind Vec to provider "truss/collections/vec/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let source = r#"
record Item { content: ByteRegion, marker: UInt8 }
record Parcel { item: Item }

external function map(capacity: UnsignedWord) -> ByteRegion effects { host_io } = "memory_map"
external function unmap(region: ByteRegion) -> () effects { host_io } = "memory_unmap"

function write_first(bytes: &mutable Slice<UInt8>, value: UInt8) -> () effects { write(bytes) } {
    if bytes.len == 1 { bytes[0] = value }
}

function create(marker: UInt8) -> Parcel effects { host_io } {
    let mutable content = map(1)
    write_first(&mutable content, marker)
    Parcel { item: Item { content: content, marker: marker } }
}

function read_first(bytes: &Slice<UInt8>) -> UInt8 effects { read(bytes) } {
    if bytes.len == 1 { bytes[0] } else { 0 }
}

function inspect(parcel: Parcel, marker: UInt8) -> Bool effects { host_io } {
    let content = parcel.item.content
    let okay = parcel.item.marker == marker and read_first(&content) == marker
    unmap(content)
    okay
}

function drop_remaining(vector: Storage<Parcel>) -> () effects { host_io } {
    let mutable storage = vector
    while storage.len != 0 {
        match pop_initialized(storage) {
            Some(parcel) => unmap(parcel.item.content),
            None => {},
        }
    }
    match release_empty_storage(storage) {
        Some(nonempty) => drop_remaining(nonempty),
        None => {},
    }
}

function exercise() -> Result<UInt8, AllocationError> imports Vector = Vec effects { host_io } {
    let mutable vector = try Vector.with_capacity<Parcel>(2)
    let first = match try_initialize_next(vector, create(41)) {
        Success(_) => true,
        Error(parcel) => { unmap(parcel.item.content); false },
    }
    let second = match try_initialize_next(vector, create(87)) {
        Success(_) => true,
        Error(parcel) => { unmap(parcel.item.content); false },
    }
    let original = match Vector.grow<Parcel>(vector, 18446744073709551615) {
        Success(unexpected) => { drop_remaining(unexpected); return Success(1) },
        Error(failure) => {
            let recovered = failure.original
            if failure.reason != AllocationError.SizeOverflow or recovered.len != 2 or recovered.capacity != 2 {
                drop_remaining(recovered)
                return Success(2)
            }
            recovered
        },
    }
    let mutable grown = match Vector.grow<Parcel>(original, 4) {
        Success(expanded) => expanded,
        Error(failure) => { drop_remaining(failure.original); return Error(failure.reason) },
    }
    let extent = grown.len == 2 and grown.capacity >= 4
    let last = match pop_initialized(grown) { Some(parcel) => inspect(parcel, 87), None => false, }
    let first_kept = match pop_initialized(grown) { Some(parcel) => inspect(parcel, 41), None => false, }
    drop_remaining(grown)
    Success(if first and second and extent and last and first_kept { 0 } else { 3 })
}

function check_words(words: &Slice<UInt16>) -> Bool effects { read(words) } {
    words.len == 3 and words[0] == 1379 and words[1] == 263 and words[2] == 63224
}

function transfer_into_nonempty() -> Result<UInt8, AllocationError> effects { host_io } {
    let mutable source = try allocate<UInt16>(2)
    defer release_storage(source)
    let mutable destination = try allocate<UInt16>(3)
    defer release_storage(destination)
    let mutable small = try allocate<UInt16>(2)
    defer release_storage(small)
    initialize_next(source, 263)
    initialize_next(source, 63224)
    initialize_next(destination, 1379)
    initialize_next(small, 91)
    if transfer_initialized(source, small) { return Success(5) }
    if small.len != 1 or source.len != 2 { return Success(6) }
    if transfer_initialized(source, destination) == false { return Success(7) }
    if source.len != 0 or check_words(&destination) == false { return Success(8) }
    Success(0)
}

function main() -> UInt8 effects { host_io } {
    let status: UInt8 = match exercise() { Success(code) => code, Error(_) => 4 }
    if status != 0 { return status }
    match transfer_into_nonempty() { Success(code) => code, Error(_) => 9 }
}
"#;
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), compiler.as_path()];
    for compiler in compilers {
        for args in [&["build"][..], &["check", "--replay-only"], &["run"]] {
            succeed(
                Command::new(compiler)
                    .current_dir(&package)
                    .args(args)
                    .output()
                    .unwrap(),
            );
        }
    }
    let aliased = source.replace(
        "transfer_initialized(source, destination)",
        "transfer_initialized(source, source)",
    );
    fs::write(&entry, aliased).unwrap();
    for compiler in compilers {
        let result = Command::new(compiler)
            .current_dir(&package)
            .arg("check")
            .output()
            .unwrap();
        assert!(
            !result.status.success(),
            "{} accepted aliased transfer",
            compiler.display()
        );
    }
}
