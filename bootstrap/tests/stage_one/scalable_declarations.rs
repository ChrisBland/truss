use super::*;
use std::fmt::Write;

#[test]
fn both_compilers_resolve_long_constant_chains_and_wide_enums() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("large-declarations");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"large-declarations\" {}\n",
    )
    .unwrap();
    let mut source = String::new();
    for index in 0..4096 {
        writeln!(source, "const C{index}: UInt64 = C{} + 1", index + 1).unwrap();
    }
    source.push_str("const C4096: UInt64 = 0\nenum Many {\n");
    for index in 0..512 {
        writeln!(source, "V{index},").unwrap();
    }
    source.push_str("}\nfunction choose(value: Many) -> UInt64 { match value {\n");
    for index in 0..512 {
        writeln!(source, "V{index} => {index},").unwrap();
    }
    source.push_str("} }\nfunction main() -> UInt8 { if C0 == 4096 and choose(Many.V511) == 511 { 0 } else { 1 } }\n");
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        succeed(bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg("run"),
        ));
    }
    fs::write(
        &entry,
        source.replace("const C4096: UInt64 = 0", "const C4096: UInt64 = C0"),
    )
    .unwrap();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let result = bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg("check"),
        );
        assert_rejected(&result, &["constant"]);
    }
}
