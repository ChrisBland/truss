use super::*;

fn nested(depth: usize, leaf: &str, opening: &str) -> String {
    format!("{}{}{}", opening.repeat(depth), leaf, ")".repeat(depth))
}

#[test]
fn both_compilers_transfer_wide_owned_values_across_package_calls() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("provider-width");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "provider-width" {
    requires Transfer from "local/transfer" version "1"
    bind Transfer to provider "local/inline-transfer" version "1"
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    fs::write(
        package.join("main.truss"),
        r#"
record Wide { first: UInt8, bytes: [UInt8; 64] }
record Parcel { wide: Wide, owner: ByteRegion }

function make(size: UInt64) -> Parcel imports M = Memory effects { host_io } {
    Parcel { wide: Wide { first: 7, bytes: [19; 64] }, owner: M.reserve(size) }
}

function consume_parcel(parcel: Parcel, size: UInt64) -> Bool imports M = Memory effects { host_io } {
    let owner = parcel.owner
    let length = owner.len
    M.release(owner)
    length == size and parcel.wide.first == 7 and parcel.wide.bytes[63] == 19
}

function main() -> UInt8 imports T = Transfer effects { host_io } {
    match T.transfer<Parcel>(make(13), true) {
        Success(parcel) => { if consume_parcel(parcel, 13) == false { return 1 } },
        Error(parcel) => { let ignored = consume_parcel(parcel, 13); return 2 },
    };
    match T.transfer<Parcel>(make(17), false) {
        Success(parcel) => { let ignored = consume_parcel(parcel, 17); 3 },
        Error(parcel) => { if consume_parcel(parcel, 17) { 37 } else { 4 } },
    }
}
"#,
    )
    .unwrap();
    let contract = package.join("packages/local/transfer/1");
    let provider = package.join("packages/local/inline-transfer/1");
    for (directory, name) in [(&contract, "transfer"), (&provider, "inline-transfer")] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            format!("package \"local/{name}\" {{}}"),
        )
        .unwrap();
    }
    fs::write(
        contract.join("module.truss"),
        r#"contract Transfer {
            function transfer<Item>(item: Item, expected: Bool) -> Result<Item, Item> terminates
        }"#,
    )
    .unwrap();
    fs::write(
        provider.join("module.truss"),
        r#"implementation InlineTransfer of Transfer {
            function transfer<Item>(item: Item, expected: Bool) -> Result<Item, Item> {
                if expected { Success(item) } else { Error(item) }
            }
        }"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        let command = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(command(&["check"]));
        succeed(command(&["build"]));
        succeed(command(&["check", "--replay-only"]));
        let output = bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/provider-width"),
        ));
        assert_eq!(output.status.code(), Some(37), "{compiler:?}: {output:?}");
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}

#[test]
fn both_compilers_return_wide_values_and_owned_payloads_indirectly() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("indirect-results");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "indirect-results" {
    requires Memory from "truss/memory/regions" version "1.0.0"
    bind Memory to provider "truss/memory/regions/system" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    fs::write(
        package.join("main.truss"),
        r#"
record Wide {
    a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8,
    f: UInt8, g: UInt8, h: UInt8, i: UInt8,
}
record Lease { prefix: Wide, region: ByteRegion }
enum Fault { Failed }

function initial() -> Wide
    ensures result.i == 9
    terminates
{
    Wide { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: 9 }
}

function forward() -> Wide
    ensures result.i == 9
    terminates
{
    initial()
}

function revise(value: Wide, last: UInt8) -> Wide {
    let mutable updated = value
    updated.i = last
    updated
}

function gate(fail: Bool) -> Result<UInt8, Fault> {
    if fail { Error(Failed) } else { Success(37) }
}

function cleanup(region: ByteRegion) -> () imports H = Memory effects { host_io, write_stdout } {
    write_byte(if region.len == 1 { 'D' } else { 'X' })
    H.release(region)
}

function lease(value: Wide, fail: Bool) -> Result<Lease, Fault>
    imports H = Memory effects { host_io, write_stdout }
{
    let scratch = H.reserve(1)
    defer cleanup(scratch)
    let last = try gate(fail)
    let changed = revise(value, last)
    Success(Lease { prefix: changed, region: H.reserve(17) })
}

function main() -> UInt8 imports H = Memory effects { host_io, write_stdout } {
    let seed = forward()
    proof { assert seed.i == 9 }
    match lease(seed, true) {
        Success(value) => { H.release(value.region); return 1 },
        Error(_) => {},
    };
    match lease(seed, false) {
        Success(value) => {
            let region = value.region
            let extent = region.len
            H.release(region)
            if extent != 17 or value.prefix.a != 1 or value.prefix.h != 8 or value.prefix.i != 37
                or seed.i != 9
            { return 2 }
            write_byte('A')
            37
        },
        Error(_) => 3,
    }
}
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for (stage, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        let compile = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(compile(&["check"]));
        succeed(compile(&["build"]));
        succeed(compile(&["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/indirect-results");
        let output = bounded_output(&mut Command::new(image));
        assert_eq!(output.status.code(), Some(37), "{stage}: {output:?}");
        assert_eq!(output.stdout, b"DDA");
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}

#[test]
fn both_compilers_transport_stack_arguments_in_parameter_order() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("stack-arguments");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"stack-arguments\" {}",
    )
    .unwrap();
    let source = r#"
record Tail { first: UInt8, last: UInt8 }
record Wide { head: UnsignedWord, data: [UInt8; 112] }

function mark(byte: UInt8) -> UInt8 effects { write_stdout } {
    write_byte(byte)
    byte
}

function split(a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8, f: UInt8, g: UInt8, tail: Tail)
    -> UInt8
{
    if a == 'A' and b == 'B' and c == 'C' and d == 'D' and e == 'E' and f == 'F' and g == 'G'
        and tail.first == 'H' and tail.last == 'I'
    { tail.last } else { 0 }
}

function wide(value: Wide, extra: UInt8) -> UInt8 {
    if value.head == 9223372036854775817 and value.data[0] == 23 and value.data[111] == 29 {
        extra
    } else { 0 }
}

function call_again(value: Wide, extra: UInt8) -> UInt8 {
    let before = value.data[111]
    let result = wide(value, extra)
    if value.head == 9223372036854775817 and value.data[111] == before { result } else { 0 }
}

function use_view(a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8, f: UInt8, g: UInt8, last: &Slice<UInt8>)
    -> UInt8 effects { read(last) }
{
    if g == 7 and last.len == 2 { last[1] } else { 0 }
}

function checked(value: Wide, last: UInt8) -> UInt8
    requires last > 0
    ensures result == last - 1
    terminates
{
    last - 1
}

function main() -> UInt8 effects { write_stdout } {
    let letters = split(mark('A'), mark('B'), mark('C'), mark('D'), mark('E'), mark('F'), mark('G'),
        Tail { first: mark('H'), last: mark('I') })
    if letters != 'I' { return 1 }
    let mutable value = Wide { head: 9223372036854775817, data: [23; 112] }
    value.data[111] = 29
    if call_again(value, 37) != 37 { return 2 }
    if checked(value, 38) != 37 { return 3 }
    let bytes: [UInt8; 2] = [19, 37]
    use_view(1, 2, 3, 4, 5, 6, 7, &bytes)
}
"#;
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for (stage, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        let compile = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(compile(&["check"]));
        succeed(compile(&["build"]));
        succeed(compile(&["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/stack-arguments");
        let output = bounded_output(&mut Command::new(image));
        assert_eq!(output.status.code(), Some(37), "{stage}: {output:?}");
        assert_eq!(output.stdout, b"ABCDEFGHI");
        fs::remove_dir_all(package.join("build")).unwrap();

        fs::write(
            &entry,
            source.replace("checked(value, 38)", "checked(value, 0)"),
        )
        .unwrap();
        assert_rejected(&compile(&["check"]), &["precondition"]);
        fs::write(&entry, source).unwrap();
    }
}

#[test]
fn both_compilers_check_and_replay_stack_argument_contracts() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("stack-argument-proofs");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"stack-argument-proofs\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = r#"
record Prefix {
    a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8, f: UInt8, g: UInt8, h: UInt8,
}
record Cell { value: UInt8 }
record Wide { head: UnsignedWord, data: [UInt8; 112] }

function read_after_eight(prefix: Prefix, cell: &mutable Cell) -> UInt8
    effects { read(cell), write(cell) }
    requires cell.value == 19
    ensures result == prefix.h and unchanged(cell)
    terminates
{
    if cell.value == 19 { prefix.h } else { 0 }
}

function read_fourth(a: Wide, b: Wide, c: Wide, d: Wide) -> UnsignedWord
    ensures result == d.head
    terminates
{
    d.head
}

function prove_borrow() -> UInt8 ensures result == 37 terminates {
    let prefix = Prefix { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 37 }
    let mutable cell = Cell { value: 19 }
    read_after_eight(prefix, &mutable cell)
}

function prove_wide_call() -> UnsignedWord ensures result == 73 terminates {
    let value = Wide { head: 73, data: [41; 112] }
    read_fourth(value, value, value, value)
}

function main() -> UInt8 {
    if prove_borrow() == 37 and prove_wide_call() == 73 { 0 } else { 1 }
}
"#;
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let invoke = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for compiler in compilers {
        succeed(invoke(compiler, &["build"]));
        succeed(invoke(compiler, &["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/stack-argument-proofs");
        succeed(bounded_output(&mut Command::new(image)));
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    fs::write(
        &entry,
        source.replace("Cell { value: 19 }", "Cell { value: 18 }"),
    )
    .unwrap();
    for compiler in compilers {
        assert_rejected(&invoke(compiler, &["check"]), &["precondition"]);
    }
}

#[test]
fn both_compilers_parse_deep_calls_and_resume_builtin_operands() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("deep-calls");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"deep-calls\" { requires Identity from \"local/identity\" version \"1\" \
         bind Identity to provider \"local/inline-identity\" version \"1\" }\n",
    )
    .unwrap();
    for (coordinate, source) in [
        (
            "local/identity",
            "contract Identity { function keep(value: UInt64) -> UInt64 terminates function copy<Element>(value: Element) -> Element terminates }",
        ),
        (
            "local/inline-identity",
            "implementation InlineIdentity of Identity { function keep(value: UInt64) -> UInt64 { value } function copy<Element>(value: Element) -> Element { value } }",
        ),
    ] {
        let release = package.join("packages").join(coordinate).join("1");
        fs::create_dir_all(&release).unwrap();
        fs::write(
            release.join("package.truss"),
            format!("package \"{coordinate}\" {{}}\n"),
        )
        .unwrap();
        fs::write(release.join("module.truss"), source).unwrap();
    }
    let ordinary = nested(1_200, "37", "same(");
    let generic = nested(1_200, "37", "keep<UInt64>(");
    let qualified = nested(1_200, "37", "I.keep(");
    let qualified_generic = nested(1_200, "37", "I.copy<UInt64>(");
    let mixed = format!(
        "{}37{}",
        "same(keep<UInt64>(I.copy<UInt64>(UInt64(".repeat(400),
        "))))".repeat(400)
    );
    let byte = nested(1_200, "19", "UInt8(");
    let capacity = nested(1_200, "1", "same(");
    let owner = nested(1_200, "storage", "keep<Storage<UInt8>>(");
    let sender = nested(1_200, "sender", "keep<Sender<UInt8>>(");
    let record = nested(1_200, "State { value: 19 }", "keep<State>(");
    let task = nested(1_200, "task", "(");
    let handle = nested(1_200, "handle", "(");
    let cancellation = nested(1_200, "token", "(");
    let source = format!(
        r#"
record State {{ value: UInt8 }}
function same(value: UInt64) -> UInt64 {{ value }}
function keep<Element>(value: Element) -> Element {{ value }}
function ordered(value: &State) -> Bool effects {{ read(value) }} terminates {{ value.value < 100 }}
function worker(value: UInt8, token: &Cancellation) -> UInt8 effects {{ read(token) }} terminates {{
    let cancelled = cancellation_requested({cancellation})
    value
}}
function close(receiver: Receiver<UInt8>) -> () effects {{ host_io }} {{
    match try_close_receiver(receiver) {{ ReceiverClosed => {{}}, ReceiverBusy(remaining) => close(remaining) }}
}}
function main() -> UInt8 imports I = Identity effects {{ host_io }} {{
    if {ordinary} != 37 or {generic} != 37 or {qualified} != 37 or {qualified_generic} != 37 or {mixed} != 37 {{ return 1 }}
    match allocate<UInt8>({capacity}) {{
        Success(allocated) => {{
            let mutable storage = allocated
            if initialize_next(storage, {byte}) == false {{ release_storage(storage); return 2 }}
            release_storage({owner})
        }},
        Error(_) => {{ return 3 }},
    }}
    match channel<UInt8>({capacity}) {{
        Success(endpoints) => {{
            let sender = endpoints.sender
            let receiver = endpoints.receiver
            match try_send(sender, {byte}) {{ Sent => {{}}, SendFull(_) => {{}}, SendClosed(_) => {{}} }}
            match try_receive(receiver) {{ Received(_) => {{}}, Empty => {{}}, Closed => {{}} }}
            close_sender({sender})
            close(receiver)
        }},
        Error(_) => {{ return 4 }},
    }}
    match mutex({record}, ordered) {{ Success(handle) => release_mutex({handle}), Error(_) => {{ return 5 }} }}
    match spawn(worker, {byte}) {{
        Success(task) => {{ if join({task}) != 19 {{ return 6 }} }},
        Error(_) => {{ return 7 }},
    }}
    0
}}
"#
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        succeed(bounded_output(
            Command::new(compiler).current_dir(&package).arg("build"),
        ));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/deep-calls"),
        )));
        succeed(bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .args(["check", "--replay-only"]),
        ));
    }

    // The first argument captures the owner across every continuation of the
    // second argument; nested calls cannot release that captured allocation.
    let invalid = format!(
        r#"
function same(value: UInt64) -> UInt64 {{ value }}
function release_index(values: Storage<UInt8>) -> UInt64 effects {{ host_io }} {{ release_storage(values); 0 }}
function use(view: &Slice<UInt8>, marker: UInt64) -> UInt8 effects {{ read(view) }} {{ if view.len == 0 {{ 0 }} else {{ view[0] }} }}
function invalid(values: Storage<UInt8>) -> UInt8 effects {{ host_io }} {{ use(&values, {}) }}
function main() -> UInt8 {{ 0 }}
"#,
        nested(1_200, "release_index(values)", "same(")
    );
    fs::write(entry, invalid).unwrap();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let output = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
        assert_rejected(&output, &["captured", "conflicting borrow"]);
    }
}
