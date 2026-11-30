#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT_FIXTURE: AtomicUsize = AtomicUsize::new(0);

struct Package(PathBuf);

impl Package {
    fn new() -> Self {
        let root = loop {
            let id = NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("truss-aggregate-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => break path,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("creating aggregate test package: {error}"),
            }
        };
        let package = Self(root);
        fs::write(
            package.0.join("package.truss"),
            "package \"aggregate\" {}\n",
        )
        .unwrap();
        let output = package.run(&["lock"]);
        assert!(output.status.success(), "{output:?}");
        package
    }

    fn source(&self, source: &str) {
        fs::write(self.0.join("main.truss"), source).unwrap();
    }

    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap()
    }
}

impl Drop for Package {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn runs_record_sequences_with_multiword_strides_and_disjoint_views() {
    let package = Package::new();
    package.source(
        r#"
record Header { kind: UInt8, size: UInt32 }
record Entry { header: Header, valid: Bool }

function replace(left: &mutable Slice<Entry>, right: &mutable Slice<Entry>)
    -> () effects { write(left), write(right) }
    requires left.len == 1 and right.len == 2
    terminates
{
    left[0] = Entry { header: Header { kind: 7, size: 31 }, valid: true }
    right[1] = Entry { header: Header { kind: 9, size: 42 }, valid: true }
}

function select(entries: &Slice<Entry>, index: UnsignedWord) -> Entry
    effects { read(entries) }
    requires index < entries.len
    terminates
{ entries[index] }

function set<Value>(entries: &mutable Slice<Value>, index: UnsignedWord, value: Value) -> ()
    effects { write(entries) }
    requires index < entries.len
    terminates
{ entries[index] = value }

function literal() -> UInt8 {
    let entries: [Entry; 2] = [
        Entry { header: Header { kind: 14, size: 63 }, valid: false },
        Entry { header: Header { kind: 15, size: 64 }, valid: true },
    ]
    let copied = select(&entries, 1)
    if copied.valid and copied.header.size == 64 { copied.header.kind } else { 0 }
}

function main() -> UInt8 {
    let zero = Entry { header: Header { kind: 0, size: 0 }, valid: false }
    let mutable entries: [Entry; 3] = [zero; 3]
    let middle: UnsignedWord = 1
    replace(&mutable entries[0..middle], &mutable entries[middle..3]);
    if entries.len != 3 or entries[0].header.size != 31 { return 1 }
    if entries[1].valid or entries[1].header.kind != 0 { return 2 }
    let found = select(&entries, 2)
    if found.header.kind != 9 or found.header.size != 42 or found.valid == false { return 3 }
    set<Entry>(&mutable entries, 1, found);
    if entries[1].header.kind != 9 or literal() != 15 { return 4 }
    0
}
"#,
    );
    let output = package.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn rejects_record_sequence_type_and_borrow_mismatches() {
    let package = Package::new();
    for (source, diagnostic) in [
        (
            r#"
record Pair { value: UInt8 }
record Other { value: UInt8 }
function read(entries: &Slice<Pair>) -> () {}
function main() -> UInt8 {
    let entries: [Other; 1] = [Other { value: 9 }; 1]
    read(&entries);
    0
}
"#,
            "expected",
        ),
        (
            r#"
record Entry { value: UInt8 }
function overwrite(left: &mutable Slice<Entry>, right: &mutable Slice<Entry>) -> () {}
function main() -> UInt8 {
    let mutable entries: [Entry; 3] = [Entry { value: 0 }; 3]
    overwrite(&mutable entries[0..2], &mutable entries[1..3]);
    0
}
"#,
            "aliases an exclusive borrow",
        ),
        (
            r#"
record Entry { value: UInt8 }
function read(entries: &Slice<Entry>) -> Entry effects { read(entries) } terminates { entries[0] }
function main() -> UInt8 { 0 }
"#,
            "cannot prove read index is in bounds",
        ),
        (
            r#"
record Entry { value: UInt8 }
function overwrite(entries: &mutable Slice<Entry>) -> ()
    effects { write(entries) }
    requires entries.len > 0
    ensures unchanged(entries)
    terminates
{ entries[0] = Entry { value: 1 } }
function main() -> UInt8 { 0 }
"#,
            "postcondition",
        ),
    ] {
        package.source(source);
        let output = package.run(&["check"]);
        assert!(!output.status.success(), "{source}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(diagnostic),
            "{output:?}"
        );
    }
}

#[test]
fn checks_a_record_store_index_before_evaluating_the_value() {
    let package = Package::new();
    package.source(
        r#"
record Entry { first: UInt8, second: UInt8, third: UInt8 }
function make_entry() -> Entry effects { write_stderr } {
    write_error_byte(65)
    Entry { first: 1, second: 2, third: 3 }
}
function main() -> UInt8 effects { write_stderr } {
    let mutable entries: [Entry; 1] = [Entry { first: 0, second: 0, third: 0 }; 1]
    entries[1] = make_entry()
    0
}
"#,
    );
    let output = package.run(&["build"]);
    assert!(output.status.success(), "{output:?}");
    let trapped = Command::new(package.0.join("build/aarch64-apple-darwin/aggregate"))
        .output()
        .unwrap();
    assert!(!trapped.status.success(), "{trapped:?}");
    assert!(trapped.stderr.is_empty(), "{trapped:?}");
}

#[test]
fn runs_records_and_tagged_values_through_native_calls() {
    let package = Package::new();
    package.source(
        r#"
record Envelope { enabled: Bool, payload: Header }
record Header { len: UnsignedWord, mark: UInt8 }
enum Outcome { Empty, Ready(Envelope, UInt8), Unknown }
enum Fault { Bad }
enum Wide { Full(UInt8, UInt8, UInt8, UInt8, UInt8, UInt8, UInt8) }

function ready(value: Envelope, extra: UInt8) -> Outcome { Ready(value, extra) }

function sum(value: Outcome) -> UInt8 {
    match value {
        Ready(found, extra) => {
            if found.enabled { UInt8(found.payload.len) + found.payload.mark + extra } else { 31 }
        },
        Unknown => 32,
        Empty => 33,
    }
}

function from_option(value: Option<UInt8>) -> UInt8 {
    match value { Some(byte) => byte, None => 0 }
}

function option(present: Bool) -> Option<UInt8> {
    if present { Some(7) } else { None }
}

function failure() -> Result<UInt8, Fault> { Error(Bad) }

function result_tag() -> UInt8 {
    match failure() { Success(byte) => byte, Error(err) => match err { Bad => 42 } }
}

function wide() -> Wide { Full(1, 2, 3, 4, 5, 6, 7) }
function last(value: Wide) -> UInt8 {
    match value { Full(_, _, _, _, _, _, byte) => byte }
}

function main() -> UInt8 {
    let mutable value = Envelope { payload: Header { mark: 2, len: 3 }, enabled: true }
    let original = value
    value.payload.len = 6
    if sum(ready(original, 1)) != 6 { return 1 }
    if sum(ready(value, 1)) != 9 { return 2 }
    if sum(Outcome.Empty) != 33 { return 3 }
    if from_option(option(true)) != 7 or from_option(option(false)) != 0 { return 4 }
    if result_tag() != 42 { return 5 }
    if last(wide()) != 7 { return 6 }
    0
}
"#,
    );
    let output = package.run(&["run"]);
    assert!(
        output.status.success(),
        "{}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
    );
}

#[test]
fn rejects_recursive_layouts_and_incomplete_matches() {
    let package = Package::new();
    for (source, expected) in [
        (
            "record Node { next: Option<Node> } function main() -> UInt8 { 0 }",
            "recursive executable layout",
        ),
        (
            "enum Choice { First, Second } function main() -> UInt8 { match First { First => 0 } }",
            "non-exhaustive match",
        ),
        (
            "record Pair { x: UInt8, y: UInt8 } function main() -> UInt8 { let pair = Pair { x: 0 } pair.x }",
            "record literal is missing field y",
        ),
    ] {
        package.source(source);
        let output = package.run(&["check"]);
        assert!(!output.status.success(), "{output:?}");
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(diagnostic.contains(expected), "{diagnostic}");
    }
}

#[test]
fn borrowed_records_use_disjoint_nested_places_and_preserve_owned_copies() {
    let package = Package::new();
    package.source(
        r#"
record Cell { value: UInt8 }
record Pair { left: Cell, right: Cell }

function write_both(first: &mutable Cell, second: &mutable Cell) -> ()
    effects { write(first), write(second) }
{
    first.value = 21
    second.value = 22
}

function update(pair: &mutable Pair) -> () effects { write(pair) } {
    write_both(&mutable pair.left, &mutable pair.right);
}

function observe(first: &Cell, second: &Cell) -> UInt8
    effects { read(first), read(second) }
{
    first.value + second.value
}

function main() -> UInt8 {
    let mutable pair = Pair { left: Cell { value: 1 }, right: Cell { value: 2 } }
    let before = pair
    update(&mutable pair);
    if observe(&pair.left, &pair.right) != 43 { return 1 }
    if observe(&pair.right, &pair.right) != 44 { return 2 }
    if before.left.value != 1 or (&pair).left.value != 21 { return 3 }
    0
}
"#,
    );
    let output = package.run(&["run"]);
    assert!(
        output.status.success(),
        "{}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
    );
}

#[test]
fn rejects_overlapping_record_borrows_and_undeclared_effects() {
    let package = Package::new();
    let prelude = r#"
record Cell { value: UInt8 }
record Pair { left: Cell, right: Cell }
function borrowed(pair: &mutable Pair, cell: &Cell) -> () { () }
function update(cell: &mutable Cell) -> () effects { write(cell) } { cell.value = 8 }
"#;
    for (source, expected) in [
        (
            r#"
function main() -> UInt8 {
    let mutable pair = Pair { left: Cell { value: 0 }, right: Cell { value: 0 } }
    borrowed(&mutable pair, &pair.left);
    0
}
"#,
            "aliases an exclusive borrow",
        ),
        (
            r#"
function observe(cell: &Cell) -> UInt8 { cell.value }
function main() -> UInt8 { 0 }
"#,
            "record access requires a declared read effect",
        ),
        (
            r#"
function undeclared(pair: &mutable Pair) -> () { update(&mutable pair.left) }
function main() -> UInt8 { 0 }
"#,
            "record access requires a declared write effect",
        ),
        (
            r#"
function shared(cell: &Cell) -> () { update(&mutable cell) }
function main() -> UInt8 { 0 }
"#,
            "requires a mutable record",
        ),
        (
            r#"
function main() -> UInt8 {
    let cell = Cell { value: 0 }
    let reference = &cell
    0
}
"#,
            "borrows are temporary",
        ),
    ] {
        package.source(&format!("{prelude}{source}"));
        let output = package.run(&["check"]);
        assert!(!output.status.success(), "{output:?}");
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(diagnostic.contains(expected), "{diagnostic}");
    }
}

const METER_RECORD: &str = "record Reading { available: UInt8 }\n";
const METER_CONTRACT: &str = r#"
contract Meter {
    function make() -> Reading terminates
    function reset(state: &mutable Reading) -> () effects { write(state) } terminates
}
"#;
const METER_PROVIDER: &str = r#"
implementation Fixed of Meter {
    function make() -> Reading { Reading { available: 0 } }
    function reset(state: &mutable Reading) -> () { state.available = 9 }
}
"#;

fn meter_package(record_in_contract: bool) -> Package {
    let package = Package::new();
    fs::write(
        package.0.join("package.truss"),
        r#"
package "aggregate" {
    requires Meter from "tests/meter" version "1"
    bind Meter to provider "tests/fixed-meter" version "1"
}
"#,
    )
    .unwrap();
    let declaration = if record_in_contract { METER_RECORD } else { "" };
    let contract = format!("{declaration}{METER_CONTRACT}");
    for (name, source) in [
        ("meter", contract.as_str()),
        ("fixed-meter", METER_PROVIDER),
    ] {
        let folder = package.0.join("packages/tests").join(name).join("1");
        fs::create_dir_all(&folder).unwrap();
        fs::write(
            folder.join("package.truss"),
            format!("package \"tests/{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(folder.join("module.truss"), source).unwrap();
    }
    let lock = package.run(&["lock"]);
    assert!(lock.status.success(), "{lock:?}");
    package
}

#[test]
fn checks_and_links_provider_mutation_through_a_record_parameter() {
    let package = meter_package(true);
    package.source(
        r#"
function main() -> UInt8 imports MeterProvider = Meter {
    let mutable state: MeterProvider.Reading = MeterProvider.make()
    MeterProvider.reset(&mutable state);
    if state.available == 9 { 0 } else { 1 }
}
"#,
    );
    let result = package.run(&["run"]);
    assert!(
        result.status.success(),
        "{}: {}",
        result.status,
        String::from_utf8_lossy(&result.stderr),
    );
}

#[test]
fn contract_signatures_cannot_resolve_records_from_the_application() {
    let package = meter_package(false);
    package.source(&format!(
        "{METER_RECORD}{}",
        r#"
function main() -> UInt8 imports MeterProvider = Meter {
    let mutable state = MeterProvider.make()
    MeterProvider.reset(&mutable state);
    if state.available == 9 { 0 } else { 1 }
}
"#
    ));
    let output = package.run(&["check"]);
    assert!(!output.status.success(), "{output:?}");
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(error.contains("unknown executable type Reading"), "{error}");
}

#[test]
fn copies_inline_array_fields_and_mutates_disjoint_views() {
    let package = Package::new();
    package.source(
        r#"
record Reading {
    empty: [UInt8; 0],
    samples: [UInt16; 3],
    marker: UInt8,
    totals: [UnsignedWord; 2],
}

function make() -> Reading {
    let mutable samples: [UInt16; 3] = [257, 513, 769]
    let state = Reading { empty: [], samples: samples, marker: 9, totals: [0; 2] }
    samples[0] = 0
    state
}

function mark(samples: &mutable Slice<UInt16>, totals: &mutable Slice<UnsignedWord>) -> ()
    effects { write(samples), write(totals) }
{
    samples[2] = 1234
    totals[0] = 78
}

function change(state: &mutable Reading) -> () effects { read(state), write(state) } {
    let next = state.samples[0] + 1
    state.samples[1] = next
    state.totals = [6; 2]
    mark(&mutable state.samples, &mutable state.totals);
}

function select(state: &Reading, index: UnsignedWord) -> UInt16
    effects { read(state) }
    requires index < 3
    terminates
{
    state.samples[index]
}

function check_empty(state: &mutable Reading, empty: &Slice<UInt8>) -> Bool {
    state.empty.len == empty.len
}

function main() -> UInt8 {
    let mutable reading = make()
    let before = reading
    change(&mutable reading);
    if select(&before, 0) != 257 or select(&before, 2) != 769 { return 1 }
    if select(&reading, 1) != 258 or select(&reading, 2) != 1234 { return 2 }
    if reading.marker != 9 or reading.totals[0] != 78 or reading.totals[1] != 6 { return 3 }
    if (&reading).samples.len != 3 { return 4 }
    if check_empty(&mutable reading, &reading.empty) == false { return 5 }
    0
}
"#,
    );
    let output = package.run(&["run"]);
    assert!(
        output.status.success(),
        "{}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
    );
}

#[test]
fn rejects_overlapping_array_field_views_and_escaped_storage() {
    let package = Package::new();
    let prelude = r#"
record Row { elements: [UInt8; 3], flag: UInt8 }
function read_pair(row: &mutable Row, elements: &Slice<UInt8>) -> () { () }
"#;
    for (source, expected) in [
        (
            r#"
function main() -> UInt8 {
    let mutable row = Row { elements: [0; 3], flag: 1 }
    read_pair(&mutable row, &row.elements);
    0
}
"#,
            "aliases an exclusive borrow",
        ),
        (
            r#"
function main() -> UInt8 {
    let row = Row { elements: [0; 3], flag: 1 }
    let view = row.elements
    0
}
"#,
            "inline array fields require indexing",
        ),
        (
            r#"
function get(row: &Row) -> UInt8 { row.elements[0] }
function main() -> UInt8 { 0 }
"#,
            "record access requires a declared read effect",
        ),
        (
            r#"
record Large { elements: [UnsignedWord; 16] }
function main() -> UInt8 { 0 }
"#,
            "exceeds the 15-word aggregate layout limit",
        ),
    ] {
        package.source(&format!("{prelude}{source}"));
        let output = package.run(&["check"]);
        assert!(!output.status.success(), "{output:?}");
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(diagnostic.contains(expected), "{diagnostic}");
    }
}
