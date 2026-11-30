use super::*;

const SOURCE: &str = r#"
function tail(input: &Slice<UInt8>) -> &Slice<UInt8> borrows input effects { read(input) } {
    &input[1..input.len]
}

function forward(input: &Slice<UInt8>, other: &Slice<UInt8>) -> &Slice<UInt8> borrows input
    effects { read(input), read(other) }
{
    if other.len > 0 { return tail(input) }
    input
}

function entire(input: &Slice<UInt8>) -> &Slice<UInt8> borrows input
    ensures result.len == input.len
    terminates
    effects { read(input) }
{
    input
}

function entire_length(input: &Slice<UInt8>) -> UInt64
    ensures result == input.len
    terminates
    effects { read(input) }
{
    entire(input).len
}

function read_first(view: &Slice<UInt8>) -> UInt8 effects { read(view) } { view[0] }

function read_after(view: &Slice<UInt8>, ignored: UInt8) -> UInt8 effects { read(view) } {
    read_first(view)
}

function mutate(view: &mutable Slice<UInt8>) -> UInt8 effects { write(view) } {
    view[0] = 1
    0
}

function overwrite(shared: &Slice<UInt8>, exclusive: &mutable Slice<UInt8>) -> UInt8
    effects { read(shared), write(exclusive) }
{
    exclusive[0] = 1
    shared[0]
}

function main() -> UInt8 {
    let mutable bytes: [UInt8; 3] = [19, 37, 41]
    let other: [UInt8; 1] = [17]
    if entire_length(&bytes) != 3 { return 0 }
    read_first(forward(&bytes, &other))
}
"#;

#[test]
fn both_compilers_tie_returned_temporary_views_to_the_declared_input() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("returned-views");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"returned-views\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    for (stage, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        let run = |action: &str, arguments: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .arg(action)
                    .args(arguments),
            )
        };
        succeed(run("check", &[]));
        succeed(run("build", &[]));
        succeed(run("check", &["--replay-only"]));
        let output = run("run", &[]);
        assert_eq!(output.status.code(), Some(37), "{stage}: {output:?}");

        for (from, to) in [
            ("borrows input effects", "effects"),
            (
                "&input[1..input.len]",
                "let local: [UInt8; 1] = [19]; &local",
            ),
            ("return tail(input)", "return tail(other)"),
            (
                "read_first(forward(&bytes, &other))",
                "overwrite(forward(&bytes, &other), &mutable bytes)",
            ),
            (
                "read_first(forward(&bytes, &other))",
                "read_after(forward(&bytes, &other), mutate(&mutable bytes))",
            ),
            (
                "read_first(forward(&bytes, &other))",
                "let saved = forward(&bytes, &other); read_first(saved)",
            ),
        ] {
            let rejected = SOURCE.replacen(from, to, 1);
            assert_ne!(rejected, SOURCE);
            fs::write(&entry, rejected).unwrap();
            assert_rejected(&run("check", &[]), &["borrow", "view", "signature"]);
        }
        fs::write(&entry, SOURCE).unwrap();
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}
