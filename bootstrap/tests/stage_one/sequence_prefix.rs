use super::*;

const MAP_CLIENT: &str = r#"
function locate(rows: &Slice<M.MapEntry<Int16, Int32>>, used: UnsignedWord, key: Int16, witness: UnsignedWord)
    -> UnsignedWord imports M = Map effects { read(rows) }
    requires witness < used and used <= rows.len
    terminates
{
    match M.find_integer<Int16, Int32>(rows, used, key) {
        Some(first) => {
            if witness < first {
                proof { assert instantiate(prior, first, rows[prior].key != key, witness) }
                proof { assert rows[witness].key != key }
            }
            first
        },
        None => {
            proof { assert instantiate(prior, used, rows[prior].key != key, witness) }
            proof { assert rows[witness].key != key }
            used
        },
    }
}

function rejected(rows: &mutable Slice<M.MapEntry<Int16, Int32>>, used: UnsignedWord, key: Int16, witness: UnsignedWord)
    -> Bool imports M = Map effects { read(rows), write(rows) }
    requires witness < used and used == rows.len
    terminates
{
    let change = M.insert_integers<Int16, Int32>(rows, used, key, -89)
    if change.stored { return false }
    proof { assert instantiate(prior, used, rows[prior].key != key, witness) }
    proof { assert rows[witness].key != key }
    true
}

function main() -> UInt8 imports M = Map {
    let mutable rows: [M.MapEntry<Int16, Int32>; 4] = [
        M.MapEntry { key: -40, value: -25 },
        M.MapEntry { key: 1, value: 37 },
        M.MapEntry { key: -40, value: -54 },
        M.MapEntry { key: -40, value: -69 },
    ]
    if locate(&rows[1..4], 3, -40, 0) != 1 { return 1 }
    if locate(&rows[1..4], 3, -11, 2) != 3 { return 2 }
    if rejected(&mutable rows[1..4], 3, -11, 2) == false { return 3 }
    if rows[0].value == -25 and rows[2].value == -54 and rows[3].value == -69 { 0 } else { 4 }
}
"#;

const SCALAR_CLIENT: &str = r#"
function inspect(input: &Slice<Int16>) -> Bool effects { read(input) }
    ensures if result { forall(j, input.len, input[j] >= 0) } else { true }
    terminates
{
    let mutable index: UnsignedWord = 0
    while index < input.len
        invariant index <= input.len
        invariant forall(j, index, input[j] >= 0)
        decreases input.len - index
    {
        if input[index] < 0 { return false }
        index = index + 1
    }
    true
}

function select(input: &Slice<Int16>, used: UnsignedWord, witness: UnsignedWord) -> Int16 effects { read(input) }
    requires forall(j, used, input[j] >= 0) and witness < used
    ensures result >= 0
    terminates
{
    proof { assert instantiate(j, used, input[j] >= 0, witness) }
    input[witness]
}

function test_subview(input: &Slice<Int16>) -> Int16 effects { read(input) }
    requires input.len == 4
    ensures result >= 0
    terminates
{
    if inspect(&input[1..4]) == false { return 0 }
    select(&input[2..4], 2, 1)
}

function forget(input: &mutable Slice<Int16>, value: Int16) -> () effects { write(input) }
    requires forall(j, input.len, input[j] >= 0) and input.len > 0
    terminates
{
    input[0] = value
}

function edit_tail(input: &mutable Slice<Int16>, used: UnsignedWord, witness: UnsignedWord)
    -> () effects { read(input), write(input) }
    requires used < input.len and witness < used
        and forall(j, used, input[j] >= 0)
    ensures forall(j, used, input[j] >= 0) and forall(j, used, old(input[j]) >= 0)
    terminates
{
    input[used] = -7
    proof { assert instantiate(j, used, old(input[j]) >= 0, witness) }
    proof { assert old(input[witness]) >= 0 }
    proof { assert instantiate(j, used, input[j] >= 0, witness) }
    proof { assert input[witness] >= 0 }
}

function stamp(input: &mutable Slice<Int16>) -> () effects { write(input) }
    requires input.len > 0
    terminates
{ input[0] = -8 }

function edit_subview(input: &mutable Slice<Int16>) -> () effects { write(input) }
    requires input.len >= 2 and forall(j, 1, input[j] >= 0)
    ensures forall(j, 1, input[j] >= 0)
    terminates
{ stamp(&mutable input[1..2]) }

function entry_value(input: &Slice<Int16>, witness: UnsignedWord) -> Int16 effects { read(input) }
    requires witness < input.len
    ensures exists(j, to_natural(input.len) + 1, old(input[j]) == result, witness)
    terminates
{ input[witness] }

function main() -> UInt8 {
    let input: [Int16; 4] = [-79, 0, 12, 45]
    if test_subview(&input) == 45 { 0 } else { 1 }
}
"#;

const FULL_MAP_CLIENT: &str = r#"
function replace_known(rows: &mutable Slice<M.MapEntry<Int16, Int32>>, key: Int16, witness: UnsignedWord)
    -> Bool imports M = Map effects { read(rows), write(rows) }
    requires witness < rows.len and rows[witness].key == key
    ensures result
    terminates
{
    let used = rows.len
    let change = M.insert_integers<Int16, Int32>(rows, used, key, -91)
    if change.stored { return true }
    proof { assert instantiate(prior, used, old(rows[prior].key) != key, witness) }
    false
}

function replace_second(rows: &mutable Slice<M.MapEntry<Int16, Int32>>) -> Bool
    imports M = Map effects { read(rows), write(rows) }
    requires rows.len == 3
{
    if rows[1].key != -4 { return false }
    replace_known(rows, -4, 1)
}

function main() -> UInt8 imports M = Map {
    let mutable rows: [M.MapEntry<Int16, Int32>; 4] = [
        M.MapEntry { key: -4, value: -99 },
        M.MapEntry { key: 9, value: 44 },
        M.MapEntry { key: -4, value: -22 },
        M.MapEntry { key: -4, value: -33 },
    ]
    if replace_second(&mutable rows[1..4]) == false { return 1 }
    if rows[0].value == -99 and rows[1].value == 44 and rows[2].value == -91 and rows[3].value == -33 { 0 } else { 2 }
}
"#;

#[test]
fn both_compilers_prove_full_map_replacement_from_an_entry_witness() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("map-replace");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "map-replace" {
    requires Map from "truss/collections/map" version "1.0.0"
    bind Map to provider "truss/collections/map/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(package.join("main.truss"), FULL_MAP_CLIENT).unwrap();
    compiler_package::copy_dependencies(&package);
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/map-replace"),
        )));
    }
    let author = super::map::copy_inline_map_author(&package);
    let provider = author.join("inline_map.truss");
    let original = fs::read_to_string(&provider).unwrap();
    let changed = original.replacen(
        "if used == entries.len { return failure }",
        r#"
                if used == entries.len and used != 0 {
                    entries[0] = MapEntry { key: key, value: value }
                    return MapInsertion { stored: true, replaced: true, length: used, index: 0 }
                }
                if used == entries.len { return failure }"#,
        1,
    );
    assert_ne!(changed, original);
    fs::write(&provider, changed).unwrap();
    for compiler in [c0, c1.as_path()] {
        super::map::assert_inline_map_update_rejected(compiler, &author, "insert_integers");
    }
}

#[test]
fn both_compilers_instantiate_sequence_prefixes_with_bounds_and_versions() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("scalar-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"scalar-prefix\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    for compiler in [c0, c1.as_path()] {
        fs::write(&entry, SCALAR_CLIENT).unwrap();
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/scalar-prefix"),
        )));
        for (before, after) in [
            (
                "input[0] = value",
                "input[0] = value\n    proof { assert forall(j, input.len, input[j] >= 0) }",
            ),
            ("select(&input[2..4], 2, 1)", "select(&input[2..4], 3, 1)"),
            ("select(&input[2..4], 2, 1)", "select(&input[0..2], 2, 1)"),
            ("input[used] = -7", "input[witness] = -7"),
            ("stamp(&mutable input[1..2])", "stamp(&mutable input[0..1])"),
        ] {
            fs::write(&entry, SCALAR_CLIENT.replace(before, after)).unwrap();
            assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
        }
    }
}

#[test]
fn both_compilers_check_first_match_and_absence_across_map_boundaries() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("map-prefix");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "map-prefix" {
    requires Map from "truss/collections/map" version "1.0.0"
    bind Map to provider "truss/collections/map/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, MAP_CLIENT).unwrap();
    compiler_package::copy_dependencies(&package);
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    for compiler in [c0, c1.as_path()] {
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/map-prefix"),
        )));
        let out_of_range = MAP_CLIENT.replace(
            "instantiate(prior, first, rows[prior].key != key, witness)",
            "instantiate(prior, first, rows[prior].key != key, first)",
        );
        fs::write(&entry, out_of_range).unwrap();
        assert_rejected(&run(compiler, &["check", "--replay-only"]), &[]);
        fs::write(&entry, MAP_CLIENT).unwrap();
    }
    let author = super::map::copy_inline_map_author(&package);
    let provider = author.join("inline_map.truss");
    let original = fs::read_to_string(&provider).unwrap();
    for (before, after) in [
        (
            "            invariant forall(prior, index, entries[prior].key != key)\n",
            "",
        ),
        (
            "if entries[index].key == key",
            "if index != 0 and entries[index].key == key",
        ),
    ] {
        let source = original.replacen(before, after, 1);
        assert_ne!(source, original);
        fs::write(&provider, source).unwrap();
        for compiler in [c0, c1.as_path()] {
            super::map::assert_inline_map_update_rejected(compiler, &author, "find_integer");
        }
    }
}

#[test]
fn both_compilers_equate_record_reads_at_checked_equal_indices() {
    let fixture = Fixture::new();
    let package = fixture.0.join("record-index-congruence");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"record-index-congruence\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let program = include_str!("../fixtures/record-index-congruence.truss");
    let stage_one = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    let controls = [
        (
            "ensures result == rows[right].key",
            "ensures result == rows[right].other",
        ),
        (
            "ensures rows[right].key == replacement",
            "ensures rows[right].key == old(rows[left].key)",
        ),
        (
            "read_same(&rows[1..rows.len], relative, relative)",
            "read_same(&rows[0..rows.len], relative, relative)",
        ),
        (
            "} else if left == right {\n        rows[left] = Entry { key: 20, other: 0 }",
            "} else if left == right {\n        rows[left] = Entry { key: 10, other: 0 }",
        ),
        (
            "function main() -> UInt8 {",
            r#"function unrelated(first: &Slice<Entry>, second: &Slice<Entry>, left: UInt64, right: UInt64)
    -> UInt64 effects { read(first), read(second) }
    requires left == right and left < first.len and right < second.len
    ensures result == second[right].key
    terminates
{
    first[left].key
}

function main() -> UInt8 {"#,
        ),
    ];
    for compiler in [c0, stage_one.as_path()] {
        fs::write(&entry, program).unwrap();
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/record-index-congruence"),
        )));
        for (before, after) in controls {
            assert_eq!(program.matches(before).count(), 1);
            fs::write(&entry, program.replacen(before, after, 1)).unwrap();
            assert_rejected(
                &run(compiler, &["check", "--diagnostic-format=json"]),
                &["proof.postcondition"],
            );
            assert!(!run(compiler, &["check", "--replay-only"]).status.success());
        }
    }
}
