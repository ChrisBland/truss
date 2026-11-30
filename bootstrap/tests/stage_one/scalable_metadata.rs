use super::*;
use std::fmt::Write;

#[test]
fn both_compilers_cache_properties_of_deep_record_layouts() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("deep-layout-properties");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"deep-layout-properties\" {}\n",
    )
    .unwrap();
    let count = 20_000;
    let mut declarations = String::new();
    let mut value = String::new();
    for id in 0..count - 1 {
        writeln!(declarations, "record Item{id} {{ value: Item{} }}", id + 1).unwrap();
    }
    writeln!(declarations, "record Item{} {{ value: UInt8 }}", count - 1).unwrap();
    for id in 0..count {
        write!(value, "Item{id} {{ value: ").unwrap();
    }
    value.push_str("19");
    value.push_str(&" }".repeat(count));
    let source = format!(
        r#"{declarations}
function worker(value: Item0) -> UInt8 ensures result == 19 terminates {{ 19 }}
function main() -> UInt8 effects {{ host_io }} {{
    let item = {value}
    let values: [Item0; 1] = [item]
    match allocate<Item0>(1) {{
        Success(allocated) => {{
            let mutable storage = allocated
            if initialize_next(storage, values[0]) == false {{ release_storage(storage); return 1 }}
            release_storage(storage)
        }},
        Error(_) => {{ return 2 }},
    }}
    match spawn(worker, item) {{
        Success(task) => {{ if join(task) == 19 {{ 0 }} else {{ 3 }} }},
        Error(_) => 4,
    }}
}}
"#
    );
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        succeed(bounded_output(
            Command::new(compiler).current_dir(&package).arg("build"),
        ));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/deep-layout-properties"),
        )));
    }

    let owned = declarations.replace("value: UInt8", "value: ByteRegion");
    fs::write(
        package.join("package.truss"),
        "package \"deep-layout-properties\" { requires Memory from \"truss/memory/regions\" version \"1.0.0\" bind Memory to provider \"truss/memory/regions/system\" version \"1.0.0\" }\n",
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let (prefix, suffix) = value.rsplit_once("19").unwrap();
    let owned_value = format!("{prefix}M.reserve(1){suffix}");
    let projection = format!("value{}", ".value".repeat(count));
    fs::write(
        &entry,
        format!(r#"{owned}
function dispose(value: Item0) -> () imports M = Memory effects {{ host_io }} {{ M.release({projection}) }}
function main() -> UInt8 imports M = Memory effects {{ host_io }} {{
    let item = {owned_value}
    dispose(item)
    0
}}
"#),
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in compilers {
        succeed(bounded_output(
            Command::new(compiler).current_dir(&package).arg("build"),
        ));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/deep-layout-properties"),
        )));
    }

    fs::write(&entry, format!("{owned}\nfunction bad(value: Item0) -> () {{ let values: [Item0; 1] = [value] }}\nfunction main() -> UInt8 {{ 0 }}\n")).unwrap();
    for compiler in compilers {
        let output = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
        assert_rejected(
            &output,
            &[
                "owned",
                "type",
                "element",
                "invalid expression or statement",
            ],
        );
    }

    // Opaque ownership stays non-transferable through transparent wrappers,
    // even in the provider that can inspect the representation.
    fs::write(
        package.join("package.truss"),
        "package \"deep-layout-properties\" { requires Handle from \"local/handle\" version \"1\" bind Handle to provider \"local/inline-handle\" version \"1\" }\n",
    )
    .unwrap();
    for (coordinate, module) in [
        (
            "local/handle",
            "contract Handle { opaque owned type Token; function identity(value: Token) -> Token terminates }",
        ),
        (
            "local/inline-handle",
            r#"implementation InlineHandle of Handle {
                representation Token { value: UInt8 }
                private record Shell { value: Token }
                private record Outer { value: Shell }
                private function worker(value: Outer) -> UInt8 terminates { 0 }
                private function invalid(value: Outer) -> UInt8 effects { host_io } {
                    match spawn(worker, value) { Success(task) => join(task), Error(_) => 0 }
                }
                function identity(value: Token) -> Token { value }
            }"#,
        ),
    ] {
        let release = package.join("packages").join(coordinate).join("1");
        fs::create_dir_all(&release).unwrap();
        fs::write(
            release.join("package.truss"),
            format!("package \"{coordinate}\" {{}}\n"),
        )
        .unwrap();
        fs::write(release.join("module.truss"), module).unwrap();
    }
    fs::write(entry, "function main() -> UInt8 { 0 }\n").unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in compilers {
        let output = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
        assert_rejected(&output, &[]);
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("spawn requires"),
            "{} rejected the opaque task for another reason: {output:?}",
            compiler.display()
        );
    }
}
