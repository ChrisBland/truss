use super::*;

const SOURCE: &str = r#"
function forward(input: Result<Storage<UInt16>, UInt16>) -> Result<Storage<UInt16>, UInt16>
    ensures match result { Success(words) => same_elements(words, words), Error(_) => true }
{ input }

function unpack(input: Result<Storage<UInt16>, UInt16>) -> Result<Storage<UInt16>, UInt16>
    ensures match result { Success(words) => same_elements(words, words), Error(_) => true }
{
    match input { Success(words) => Success(words), Error(reason) => Error(reason) }
}

record Pair { left: Storage<UInt16>, right: Storage<UInt16> }

function forward_pair(input: Option<Pair>) -> Option<Pair>
    ensures match result { Some(pair) => same_elements(pair.left, pair.left), None => true }
{ input }

function select(output: &mutable Slice<UInt8>, input: &Slice<UInt8>, copy: Bool) -> Option<UInt8>
    effects { read(input), write(output) }
    ensures match result { Some(_) => same_bytes(output, 0, input, 0, 1), None => true }
    terminates
{
    if copy and output.len > 0 and input.len > 0 {
        output[0] = input[0]
        return Some(0)
    }
    None
}

function caller(output: &mutable Slice<UInt8>, input: &Slice<UInt8>, copy: Bool) -> UInt8
    effects { read(input), read(output), write(output) }
    terminates
{
    match select(&mutable output, &input, copy) {
        Some(_) => {
            proof { assert output.len >= 1 and input.len >= 1 }
            proof { assert same_bytes(output, 0, input, 0, 1) }
            0
        },
        None => { 1 },
    }
}

function after_write(output: &mutable Slice<UInt8>, input: &Slice<UInt8>, copy: Bool) -> UInt8
    effects { read(output), write(output), read(input) }
    requires output.len >= 2 and input.len > 0
    terminates
{
    let selected = select(&mutable output, &input, copy)
    output[1] = 42
    match selected {
        Some(_) => { proof { assert same_bytes(output, 0, input, 0, 1) }; 0 },
        None => { 2 },
    }
}

function forward_region(input: Result<ByteRegion, UInt8>) -> Result<ByteRegion, UInt8>
    ensures match result { Success(bytes) => same_bytes(bytes, 0, bytes, 0, bytes.len), Error(_) => true }
{ input }

function keep_region(bytes: ByteRegion) -> Result<ByteRegion, UInt8> effects { host_io }
    ensures match result { Success(kept) => same_bytes(kept, 0, old(bytes), 0, old(bytes.len)), Error(_) => true }
{ Success(bytes) }

external function map(capacity: UnsignedWord) -> ByteRegion effects { host_io } = "memory_map"
external function unmap(region: ByteRegion) -> () effects { host_io } = "memory_unmap"

function round_trip(bytes: ByteRegion) -> UInt8 effects { host_io }
{
    match keep_region(bytes) {
        Success(kept) => {
            proof { assert same_bytes(kept, 0, old(bytes), 0, old(bytes.len)) }
            unmap(kept)
            0
        },
        Error(_) => 1,
    }
}

function main() -> UInt8 effects { host_io } {
    let mutable output: [UInt8; 2] = [0; 2]
    if caller(&mutable output, &"q", true) != 0 or output[0] != 'q' { return 1 }
    if after_write(&mutable output, &"a", true) != 0 or output[0] != 'a' { return 2 }
    if after_write(&mutable output, &"z", false) != 2 { return 3 }
    round_trip(map(1))
}
"#;

#[test]
fn both_compilers_preserve_conditional_ranges_and_opaque_result_payloads() {
    let fixture = Fixture::new();
    let package = fixture.0.join("result-sequences");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"result-sequences\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let mutations = [
        (
            "same_elements(pair.left, pair.left)",
            "same_elements(pair.left, pair.right)",
        ),
        (
            "None => { 1 },",
            "None => { proof { assert output.len >= 1 }; 1 },",
        ),
        (
            "None => { 2 },",
            "None => { proof { assert same_bytes(output, 0, input, 0, 1) }; 2 },",
        ),
        ("output[1] = 42", "output[0] = 42"),
        ("output[0] = input[0]", "output[0] = 0"),
        ("{ Success(bytes) }", "{ unmap(bytes); Success(map(1)) }"),
    ];
    for compiler in [bootstrap, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, SOURCE).unwrap();
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/result-sequences"),
        )));
        for (before, after) in mutations {
            assert_eq!(SOURCE.matches(before).count(), 1);
            fs::write(&entry, SOURCE.replace(before, after)).unwrap();
            for args in [&["check"][..], &["check", "--replay-only"]] {
                assert_proof_rejected(
                    &run(args),
                    "source verification",
                    args.contains(&"--replay-only"),
                );
            }
        }

        let bad_snapshot = SOURCE.replace(
            "proof { assert same_bytes(kept,",
            "proof { assert same_bytes(old(kept),",
        );
        assert_ne!(bad_snapshot, SOURCE);
        fs::write(&entry, bad_snapshot).unwrap();
        let expected = if compiler == bootstrap {
            "old sequence must be an entry parameter"
        } else {
            "malformed or unsupported proof expression"
        };
        assert_rejected(&run(&["check"]), &[expected]);
    }
}

#[test]
fn byte_window_bounds_guard_the_next_conjunct_inside_the_selected_arm() {
    let source = r#"
function checked(input: &Slice<UInt8>) -> Option<UInt8> effects { read(input) }
    ensures match result {
        Some(_) => same_bytes(input, 0, input, 0, 1) and input[0] == 7,
        None => true,
    }
    terminates
{
    if input.len > 0 and input[0] == 7 { return Some(0) }
    None
}

function caller(input: &Slice<UInt8>) -> UInt8 effects { read(input) } terminates {
    match checked(&input) {
        Some(_) => { proof { assert input.len > 0 and input[0] == 7 }; 1 },
        None => 0,
    }
}

function main() -> UInt8 {
    let seven: [UInt8; 1] = [7; 1]
    if caller(&seven) == 1 and caller(&"") == 0 { 0 } else { 1 }
}
"#;
    let fixture = Fixture::new();
    let package = fixture.0.join("guarded-index");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"guarded-index\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    succeed(provider_cli(&package, "lock", &[]));
    let c1 = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), c1.as_path()] {
        let run =
            |args: &[&str]| bounded_output(Command::new(compiler).current_dir(&package).args(args));
        fs::write(&entry, source).unwrap();
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/guarded-index"),
        )));
        for changed in [
            source.replace(
                "None => 0,",
                "None => { proof { assert input.len > 0 }; 0 },",
            ),
            source.replace(
                "input[0] == 7 { return Some(0) }",
                "input[0] == 8 { return Some(0) }",
            ),
        ] {
            fs::write(&entry, changed).unwrap();
            for args in [&["check"][..], &["check", "--replay-only"]] {
                assert_proof_rejected(
                    &run(args),
                    "source verification",
                    args.contains(&"--replay-only"),
                );
            }
        }
    }
}

#[test]
fn initialized_storage_windows_follow_tagged_owners_and_entry_snapshots() {
    let source = r#"
record Parcel { marker: UInt64, contents: Storage<UInt8> }

function copy(output: Storage<UInt8>, key: &Slice<UInt8>) -> Storage<UInt8>
    effects { read(key) }
    requires key.len <= output.capacity - output.len
    ensures result.len == old(output.len) + key.len and result.capacity == old(output.capacity)
        and same_bytes(result, old(output.len), key, 0, key.len)
    terminates
{
    let mutable bytes = output
    let start = bytes.len
    let capacity = bytes.capacity
    let mutable i: UInt64 = 0
    while i < key.len
        invariant i <= key.len and bytes.len == start + i and bytes.capacity == capacity
            and same_bytes(bytes, start, key, 0, i)
        decreases key.len - i
    {
        let stored = initialize_next(bytes, key[i])
        proof { assert stored }
        i = i + 1
    }
    bytes
}

function package_bytes(output: Storage<UInt8>, key: &Slice<UInt8>) -> Option<Parcel>
    effects { read(key) }
    requires key.len <= output.capacity - output.len
    ensures match result {
        Some(parcel) => same_bytes(parcel.contents, old(output.len), key, 0, key.len),
        None => true,
    }
    terminates
{
    let result = copy(output, key)
    Some(Parcel { marker: 9, contents: result })
}

function exercise(output: Storage<UInt8>, key: &Slice<UInt8>) -> UInt8
    effects { read(key), host_io }
    requires output.len == 1 and output.capacity >= 3 and key.len == 2
{
    match package_bytes(output, key) {
        Some(parcel) => {
            proof { assert same_bytes(parcel.contents, 1, key, 0, 2) }
            let mutable bytes = parcel.contents
            bytes[0] = 42
            proof { assert same_bytes(bytes, 1, key, 0, 2) }
            let matched = bytes[1] == key[0] and bytes[2] == key[1] and bytes[0] == 42
            release_storage(bytes)
            if matched { 0 } else { 1 }
        },
        None => 2,
    }
}

function keep_old_window(parcel: Parcel) -> Storage<UInt8>
    requires parcel.contents.len >= 2
    ensures same_bytes(result, 1, old(parcel.contents), 1, 1)
    terminates
{
    proof { assert same_bytes(parcel.contents, 1, old(parcel.contents), 1, 1) }
    let mutable bytes = parcel.contents
    bytes[0] = 21
    bytes
}

function main() -> UInt8 effects { host_io } {
    let mutable bytes = match allocate<UInt8>(3) {
        Success(storage) => storage,
        Error(_) => { return 3 },
    }
    let ok = initialize_next(bytes, 3)
    proof { assert ok }
    exercise(bytes, &"ab")
}
"#;
    let fixture = Fixture::new();
    let package = fixture.0.join("storage-byte-windows");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "storage-byte-windows" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    succeed(provider_cli(&package, "lock", &[]));
    let c1 = fixture.stage_one();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), c1.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/storage-byte-windows"),
        )));
        for (before, after) in [
            ("bytes[0] = 42", "bytes[1] = 42"),
            ("bytes[0] = 21", "bytes[1] = 21"),
            (
                "same_bytes(parcel.contents, 1, key, 0, 2)",
                "same_bytes(parcel.contents, 1, key, 0, 3)",
            ),
            (
                "initialize_next(bytes, key[i])",
                "initialize_next(bytes, 42)",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            assert_rejected(&run(&["check"]), &["source verification"]);
            assert_rejected(&run(&["check", "--replay-only"]), &[]);
        }

        let non_entry = source.replace(
            "same_bytes(bytes, 1, key, 0, 2)",
            "same_bytes(old(bytes), 1, key, 0, 2)",
        );
        assert_ne!(non_entry, source);
        fs::write(&entry, non_entry).unwrap();
        let expected = if compiler == c1.as_path() {
            "malformed or unsupported proof expression"
        } else {
            "old sequence must be an entry parameter"
        };
        assert_rejected(&run(&["check"]), &[expected]);
    }
}

#[test]
fn both_compilers_prove_nested_result_payloads_after_matching_the_active_tag() {
    let fixture = Fixture::new();
    let package = fixture.0.join("nested-result-proof");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "nested-result-proof" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/nested-result-proof/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/nested-result-proof"),
        )));

        for (before, after) in [
            (
                "return Broken(offset, Failure(73, offset))",
                "return Broken(offset, Failure(73, start))",
            ),
            (
                "return Broken(offset, Truncated(start))",
                "return Broken(offset, Truncated(offset))",
            ),
            (
                "return Broken(offset, Failure(73, offset))",
                "return Broken(offset, Interrupted)",
            ),
            (
                "at == progress and progress == offset",
                "at == source and progress == offset",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            assert_rejected(&invoke(&["check"]), &["source verification failed"]);
        }
        let incomplete = "            Interrupted => false,\n";
        assert_eq!(source.matches(incomplete).count(), 1);
        fs::write(&entry, source.replace(incomplete, "")).unwrap();
        assert_rejected(
            &invoke(&["check"]),
            &[
                "non-exhaustive proof match",
                "malformed or unsupported proof expression",
            ],
        );
    }
}

#[test]
fn both_compilers_check_returned_record_enum_matches() {
    let fixture = Fixture::new();
    let package = fixture.0.join("result-field-match");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "result-field-match" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/result-field-match/main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/result-field-match"),
        )));

        for (before, after) in [
            (
                "return HeadStep { status: Ready, consumed: length }",
                "return HeadStep { status: Waiting, consumed: length }",
            ),
            ("state: Finished(length)", "state: Finished(37)"),
            (
                "and found.payload.stamp == 97,",
                "and found.payload.stamp == 98,",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            assert_rejected(&invoke(&["check"]), &["source verification failed"]);
            assert_rejected(&invoke(&["check", "--replay-only"]), &[]);
        }
        let exhaustive =
            "        Pending => ready == false and result.route == 41,\n        Failed => false,\n";
        assert_eq!(source.matches(exhaustive).count(), 1);
        fs::write(
            &entry,
            source.replace(
                exhaustive,
                "        Pending => ready == false and result.route == 41,\n",
            ),
        )
        .unwrap();
        assert_rejected(
            &invoke(&["check"]),
            &[
                "non-exhaustive proof match",
                "malformed or unsupported proof expression",
            ],
        );

        let unrelated = r#"
function unrelated(input: HeadStep) -> Bool
    ensures match input.status { Ready => true, Waiting => true }
    terminates
{
    true
}
"#;
        fs::write(&entry, format!("{source}{unrelated}")).unwrap();
        assert_rejected(
            &invoke(&["check"]),
            &[
                "proof match requires a tagged result or result field of a postcondition",
                "malformed or unsupported proof expression",
            ],
        );

        fs::write(&entry, source).unwrap();
        succeed(invoke(&["check", "--replay-only"]));
    }
}
