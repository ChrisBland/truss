use super::*;

const WRITE_PAIR: &str = r#"
function write_pair(first: &mutable Slice<UInt8>, value: UInt8, second: &mutable Slice<UInt8>) -> ()
    effects { write(first), write(second) }
    requires first.len > 0 and second.len > 0
    terminates
{
    first[0] = value
    second[0] = 29
}
"#;

fn bootstrap_build(fixture: &Fixture, source: &str) -> Output {
    let package = fixture.0.join("split");
    fs::create_dir_all(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"split\" {}\n").unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    provider_cli(&package, "build", &[])
}

#[test]
fn both_compilers_split_byte_borrows_at_runtime_boundaries() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let program = format!(
        "{WRITE_PAIR}{}",
        r#"
function split(bytes: &mutable Slice<UInt8>, start: UnsignedWord, middle: UnsignedWord, end: UnsignedWord) -> ()
    effects { write(bytes) }
    requires start < middle and middle < end and end <= bytes.len
    terminates
{
    write_pair((&mutable bytes[(middle)..end]), 17, &mutable bytes[start..(middle)])
}

function main() -> UInt8 {
    let mutable bytes: [UInt8; 8] = [0; 8]
    split(&mutable bytes, 1, 3, 5)
    write_pair(&mutable bytes[2..3], 19, &mutable bytes[6..7])
    if bytes[1] == 29 and bytes[2] == 19 and bytes[3] == 17 and bytes[6] == 29
        and bytes[0] == 0 and bytes[4] == 0 and bytes[5] == 0 and bytes[7] == 0
    { 0 } else { 1 }
}
"#
    );

    succeed(bootstrap_build(&fixture, &program));
    let bootstrap_image = fixture.0.join("split/build/aarch64-apple-darwin/split");
    succeed(Command::new(bootstrap_image).output().unwrap());
    let image = succeed(fixture.compile(&compiler, program.as_bytes()));
    let executable = fixture.save_executable(&image, "split-stage-one");
    succeed(Command::new(executable).output().unwrap());

    let missing_effect = program.replace("effects { write(bytes) }", "effects { read(bytes) }");
    reject(bootstrap_build(&fixture, &missing_effect), "write effect");
    reject(
        fixture.compile(&compiler, missing_effect.as_bytes()),
        "effect",
    );
    let missing_bound = program.replace(" and end <= bytes.len", "");
    reject(
        bootstrap_build(&fixture, &missing_bound),
        "slice end is in bounds",
    );
    reject(
        fixture.compile(&compiler, missing_bound.as_bytes()),
        "proof obligation",
    );
}

#[test]
fn both_compilers_reject_overlapping_or_unstable_split_byte_borrows() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    for (arguments, alias) in [
        ("&mutable bytes[1..4], 17, &mutable bytes[2..5]", true),
        ("&mutable bytes[1..4], 17, &mutable bytes", true),
        (
            "&mutable bytes[0..middle], if true { middle = 1; 17 } else { 18 }, &mutable bytes[middle..4]",
            false,
        ),
        (
            "&mutable bytes[0..middle], touch(&mutable bytes), &mutable bytes[middle..4]",
            false,
        ),
    ] {
        let program = format!(
            "{WRITE_PAIR}{}{}{}",
            r#"
function touch(bytes: &mutable Slice<UInt8>) -> UInt8
    effects { write(bytes) }
    requires bytes.len > 0
    terminates
{
    bytes[0] = 3
    17
}

function main() -> UInt8 {
    let mutable bytes: [UInt8; 8] = [0; 8]
    let mutable middle: UnsignedWord = 2
    write_pair("#,
            arguments,
            ")\n    0\n}\n"
        );
        let bootstrap = bootstrap_build(&fixture, &program);
        let self_hosted = fixture.compile(&compiler, program.as_bytes());
        let expected = if alias {
            "aliases an exclusive borrow"
        } else {
            "requires simple arguments"
        };
        reject(bootstrap, expected);
        let expected = if alias {
            "effect"
        } else {
            "requires simple arguments"
        };
        reject(self_hosted, expected);
    }

    let stored = r#"
function main() -> UInt8 {
    let mutable bytes: [UInt8; 2] = [0; 2]
    let view = &mutable bytes[0..1]
    view[0] = 11
    0
}
"#;
    reject(bootstrap_build(&fixture, stored), "borrows are temporary");
    reject(
        fixture.compile(&compiler, stored.as_bytes()),
        "conflicting borrow",
    );

    let returned = r#"
function escape(bytes: &mutable Slice<UInt8>) -> &mutable Slice<UInt8> {
    &mutable bytes[0..1]
}
function main() -> UInt8 { 0 }
"#;
    reject(
        bootstrap_build(&fixture, returned),
        "borrowed result requires a shared slice",
    );
    reject(
        fixture.compile(&compiler, returned.as_bytes()),
        "borrowed result requires a shared slice",
    );
}

fn reject(output: Output, expected: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && stderr.contains(expected),
        "expected {expected:?} in {stderr}"
    );
}
