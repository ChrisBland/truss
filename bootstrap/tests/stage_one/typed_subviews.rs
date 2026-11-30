use super::*;

const SOURCE: &str = r#"
function first(view: &Slice<UInt16>) -> UInt16 effects { read(view) }
    requires view.len > 0
    ensures result == view[0]
    terminates
{ view[0] }

function write_first(view: &mutable Slice<UInt16>) -> () effects { write(view) }
    requires view.len > 0
    terminates
{ view[0] = 97 }

function write_neighbor(view: &mutable Slice<UInt16>) -> () effects { read(view), write(view) }
    requires view.len >= 2
    ensures view[0] == old(view[0])
    terminates
{
    let previous = first(&view[0..1])
    view[1] = 71
    proof { assert view[0] == previous }
}

function update(data: Storage<UInt16>) -> Storage<UInt16>
    requires data.len >= 3
    ensures result.len == old(data.len)
{
    let mutable values = data
    let before = first(&values[1..3])
    values[2] = 71
    write_first(&mutable values[0..1])
    let after = first(&values[1..2])
    proof { assert before == after }
    write_neighbor(&mutable values[1..3])
    values
}

function main() -> UInt8 effects { host_io } {
    let mutable data = match allocate<UInt16>(3) {
        Success(allocated) => allocated, Error(_) => { return 2 },
    }
    initialize_next(data, 11);
    initialize_next(data, 13);
    initialize_next(data, 17);
    let updated = update(data)
    let correct = updated[0] == 97 and updated[1] == 13 and updated[2] == 71
    release_storage(updated)
    if correct { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_check_typed_subview_reads_across_writes_and_calls() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("typed-subviews");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"typed-subviews\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for compiler in [c0, c1.as_path()] {
        for ty in ["UInt8", "Int8", "UInt16", "Int32", "UnsignedWord"] {
            let source = SOURCE.replace("UInt16", ty);
            fs::write(&entry, &source).unwrap();
            succeed(run(compiler, &["build"]));
            succeed(run(compiler, &["check", "--replay-only"]));
            succeed(bounded_output(&mut Command::new(
                package.join("build/aarch64-apple-darwin/typed-subviews"),
            )));
            for (before, after) in [
                ("values[2] =", "values[1] ="),
                ("&mutable values[0..1]", "&mutable values[1..2]"),
                ("view[1] = 71", "view[0] = 71"),
            ] {
                fs::write(&entry, source.replace(before, after)).unwrap();
                for args in [&["check"][..], &["check", "--replay-only"]] {
                    assert_proof_rejected(
                        &run(compiler, args),
                        "source verification failed",
                        args.contains(&"--replay-only"),
                    );
                }
            }
        }
    }
}

const INDEXED_CONTRACT: &str = r#"
contract Windows {
    function first(input: &mutable Slice<UInt16>) -> UInt16
        effects { read(input) }
        requires input.len > 0
        ensures result == input[0]
        terminates
}
"#;

const INDEXED_PROVIDER: &str = r#"
implementation InlineWindows of Windows {
    function first(values: &mutable Slice<UInt16>) -> UInt16 {
        proof { assert values[0] == values[0] }
        values[0]
    }
}
"#;

const INDEXED_CLIENT: &str = r#"
function write_first(view: &mutable Slice<UInt16>) -> () effects { write(view) }
    requires view.len > 0
    terminates
{ view[0] = 97 }

function update(data: Storage<UInt16>) -> Storage<UInt16>
    imports W = Windows
    requires data.len >= 3
    ensures result.len == old(data.len)
{
    let mutable values = data
    let before = W.first(&mutable values[1..3])
    values[2] = 71
    write_first(&mutable values[0..1])
    let after = W.first(&mutable values[1..2])
    proof { assert before == after }
    values
}

function main() -> UInt8 effects { host_io } {
    let mutable data = match allocate<UInt16>(3) {
        Success(allocated) => allocated, Error(_) => { return 2 },
    }
    initialize_next(data, 11);
    initialize_next(data, 13);
    initialize_next(data, 17);
    let updated = update(data)
    let correct = updated[0] == 97 and updated[1] == 13 and updated[2] == 71
    release_storage(updated)
    if correct { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_inherit_indexed_provider_contracts_and_publish_them_to_callers() {
    let fixture = Fixture::new();
    let c1 = fixture.stage_one();
    let package = fixture.0.join("indexed-provider");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "indexed-provider" {
    requires Windows from "local/windows" version "1.0.0"
    bind Windows to provider "local/inline-windows" version "1.0.0"
}"#,
    )
    .unwrap();
    let publish = |coordinate: &str, source: &str| {
        let release = package.join("packages").join(coordinate).join("1.0.0");
        fs::create_dir_all(&release).unwrap();
        fs::write(
            release.join("package.truss"),
            format!("package \"{coordinate}\" {{}}"),
        )
        .unwrap();
        let module = release.join("module.truss");
        fs::write(&module, source).unwrap();
        module
    };
    let entry = package.join("main.truss");
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for (ty, generic) in [
        ("UInt8", false),
        ("UInt16", false),
        ("Int32", false),
        ("UInt16", true),
    ] {
        let mut contract = INDEXED_CONTRACT.replace("UInt16", ty);
        let mut provider = INDEXED_PROVIDER.replace("UInt16", ty);
        let mut client = INDEXED_CLIENT.replace("UInt16", ty);
        if generic {
            contract = contract.replace(
                &format!("first(input: &mutable Slice<{ty}>) -> {ty}"),
                "first<Element>(input: &mutable Slice<Element>) -> Element",
            );
            provider = provider.replace(
                &format!("first(values: &mutable Slice<{ty}>) -> {ty}"),
                "first<Value>(values: &mutable Slice<Value>) -> Value",
            );
            client = client.replace("W.first(", &format!("W.first<{ty}>("));
        }
        publish("local/windows", &contract);
        let module = publish("local/inline-windows", &provider);
        fs::write(&entry, &client).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), c1.as_path()] {
            // The provider must inherit read tracking even without its own proof.
            // With a local indexed proof, the inherited flag must still publish
            // the contract to this caller, which has no indexed proof of its own.
            for implementation in [
                provider.replace("        proof { assert values[0] == values[0] }\n", ""),
                provider.clone(),
            ] {
                fs::write(&module, &implementation).unwrap();
                fs::write(&entry, &client).unwrap();
                succeed(provider_cli(&package, "lock", &[]));
                succeed(run(compiler, &["build"]));
                succeed(run(compiler, &["check", "--replay-only"]));
                succeed(bounded_output(&mut Command::new(
                    package.join("build/aarch64-apple-darwin/indexed-provider"),
                )));
            }
            for (before, after) in [
                ("values[2] =", "values[1] ="),
                ("&mutable values[0..1]", "&mutable values[1..2]"),
            ] {
                fs::write(&entry, client.replace(before, after)).unwrap();
                for args in [&["check"][..], &["check", "--replay-only"]] {
                    assert_proof_rejected(
                        &run(compiler, args),
                        "source verification failed",
                        args.contains(&"--replay-only"),
                    );
                }
            }
            fs::write(&entry, &client).unwrap();
            fs::write(
                &module,
                provider.replace("        values[0]\n", "        0\n"),
            )
            .unwrap();
            succeed(provider_cli(&package, "lock", &[]));
            for args in [&["check"][..], &["check", "--replay-only"]] {
                assert_proof_rejected(
                    &run(compiler, args),
                    "source verification failed",
                    args.contains(&"--replay-only"),
                );
            }
        }
    }
}
