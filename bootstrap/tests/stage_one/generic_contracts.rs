use super::*;

const CONTRACT: &str = r#"
contract Windows {
    function first<Element>(input: &Slice<Element>) -> Element
        effects { read(input) }
        requires input.len > 0
        terminates
    function count<Element>(input: &Slice<Element>) -> UnsignedWord effects { read(input) }
        ensures result == input.len terminates
}
"#;

const IMPLEMENTATION: &str = r#"
implementation InlineWindows of Windows {
    function first<Value>(values: &Slice<Value>) -> Value { values[0] }
    function count<Value>(values: &Slice<Value>) -> UnsignedWord { values.len }
}
"#;

const APPLICATION: &str = r#"
record Entry { key: UInt16, value: UInt8 }
function main() -> UInt8 imports W = Windows {
    let values: [UInt32; 2] = [42, 13]
    let entries: [Entry; 2] = [Entry { key: 24, value: 19 }; 2]
    if W.count<UInt32>(&values) != 2 or W.first<UInt32>(&values) != 42 { return 1 }
    let first = W.first<Entry>(&entries)
    if first.key == 24 and first.value == 19 { 0 } else { 2 }
}
"#;

fn publish(package: &Path, coordinate: &str, source: &str) -> PathBuf {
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
}

fn select_provider(package: &Path, provider: &str) {
    fs::write(
        package.join("package.truss"),
        format!(
            r#"package "generic-windows" {{
    requires Windows from "local/windows" version "1.0.0"
    bind Windows to provider "{provider}" version "1.0.0"
}}"#
        ),
    )
    .unwrap();
    succeed(provider_cli(package, "lock", &[]));
}

#[test]
fn both_compilers_specialize_public_contracts_and_recheck_provider_swaps() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("windows");
    fs::create_dir(&package).unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, APPLICATION).unwrap();
    publish(&package, "local/windows", CONTRACT);
    publish(&package, "local/inline-windows", IMPLEMENTATION);
    let alternate = IMPLEMENTATION.replace(
        "{ values.len }",
        "{ if values.len == 0 { return 0 }; values.len }",
    );
    let alternate = publish(&package, "other/windows", &alternate);
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let command = |compiler: &Path, args: &[&str]| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args)
            .output()
            .unwrap()
    };
    for provider in ["local/inline-windows", "other/windows"] {
        select_provider(&package, provider);
        for compiler in compilers {
            succeed(command(compiler, &["build"]));
            succeed(command(compiler, &["check", "--replay-only"]));
            succeed(
                Command::new(package.join("build/aarch64-apple-darwin/generic-windows"))
                    .output()
                    .unwrap(),
            );
            fs::remove_dir_all(package.join("build")).unwrap();
        }
    }

    fs::write(
        &alternate,
        IMPLEMENTATION.replace("{ values.len }", "{ 0 }"),
    )
    .unwrap();
    select_provider(&package, "other/windows");
    for compiler in compilers {
        let output = command(compiler, &["check"]);
        assert!(
            !output.status.success(),
            "{} accepted the bad provider",
            compiler.display()
        );
        assert!(String::from_utf8_lossy(&output.stderr).contains("source verification failed"));
    }

    select_provider(&package, "local/inline-windows");
    fs::write(
        entry,
        "function main() -> UInt8 imports W = Windows { let empty: [UInt8; 0] = []; W.first<UInt8>(&empty) }",
    )
    .unwrap();
    for compiler in compilers {
        let output = command(compiler, &["check"]);
        assert!(
            !output.status.success(),
            "{} accepted the unproved call",
            compiler.display()
        );
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("source verification failed"),
            "{output:?}"
        );
    }
}
