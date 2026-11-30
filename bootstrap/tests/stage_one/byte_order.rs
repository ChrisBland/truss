use super::*;

#[test]
fn both_compilers_check_and_run_byte_order_operations() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("byte-order");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "byte-order" {
    requires ByteOrder from "truss/encoding/byte-order" version "1.0.0"
    bind ByteOrder to provider "truss/encoding/byte-order/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let entry = package.join("main.truss");
    let round_trip = r#"
function main() -> UInt8 imports W = ByteOrder {
    let mutable bytes: [UInt8; 9] = [0; 9]
    bytes[8] = 17
    W.write_big_16(&mutable bytes, 4660)
    if bytes[0] != 18 or bytes[1] != 52 or W.read_big_16(&bytes) != 4660 { return 1 }
    W.write_little_16(&mutable bytes, 4660)
    if bytes[0] != 52 or bytes[1] != 18 or W.read_little_16(&bytes) != 4660 { return 2 }
    W.write_big_32(&mutable bytes, 16909060)
    if bytes[0] != 1 or bytes[3] != 4 or W.read_big_32(&bytes) != 16909060 { return 3 }
    W.write_little_32(&mutable bytes, 16909060)
    if bytes[0] != 4 or bytes[3] != 1 or W.read_little_32(&bytes) != 16909060 { return 4 }
    W.write_big_64(&mutable bytes, 72623859790382856)
    if bytes[0] != 1 or bytes[7] != 8 or W.read_big_64(&bytes) != 72623859790382856 { return 5 }
    W.write_little_64(&mutable bytes, 72623859790382856)
    if bytes[0] != 8 or bytes[7] != 1 or W.read_little_64(&bytes) != 72623859790382856 { return 6 }
    W.write_big_64(&mutable bytes, 18446744073709551615)
    if W.read_little_64(&bytes) != 18446744073709551615 or bytes[8] != 17 { return 7 }
    0
}
"#;
    fs::write(&entry, round_trip).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let invoke = |compiler: &Path, action: &str| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .output()
            .unwrap()
    };
    for compiler in compilers {
        succeed(invoke(compiler, "run"));
    }

    fs::write(
        &entry,
        r#"function main() -> UInt8 imports W = ByteOrder {
    let mutable short: [UInt8; 7] = [0; 7]
    W.write_big_64(&mutable short, 0)
    0
}"#,
    )
    .unwrap();
    for compiler in compilers {
        let output = invoke(compiler, "check");
        assert!(!output.status.success(), "{}", compiler.display());
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            error.contains("precondition") || error.contains("proof obligation"),
            "{error}"
        );
    }
}

#[test]
fn both_compilers_round_trip_signed_byte_order_against_reference() {
    use std::fmt::Write;

    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("signed-byte-order");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "signed-byte-order" {
    requires ByteOrder from "truss/encoding/byte-order" version "1.0.0"
    bind ByteOrder to provider "truss/encoding/byte-order/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);

    let mut source = String::new();
    let mut main = "function main() -> UInt8 effects { write_stdout } {\n".to_owned();
    let mut expected = Vec::new();
    for (bits, minimum, maximum, middle) in [
        (16, i64::from(i16::MIN), i64::from(i16::MAX), 513),
        (32, i64::from(i32::MIN), i64::from(i32::MAX), 65_539),
        (64, i64::MIN, i64::MAX, 72_623_859_790_382_856),
    ] {
        let width = bits / 8;
        for order in ["big", "little"] {
            let name = format!("{order}_int{bits}");
            writeln!(
                source,
                r#"
function test_{name}(value: Int{bits}) -> Bool imports W = ByteOrder effects {{ write_stdout }} {{
    let mutable bytes: [UInt8; 9] = [0; 9]
    bytes[8] = 47
    W.write_{name}(&mutable bytes, value)
    let mutable at: UnsignedWord = 0
    while at < {width} {{
        write_byte(bytes[at]);
        at = at + 1
    }}
    W.read_{name}(&bytes) == value and bytes[8] == 47
}}
"#
            )
            .unwrap();
            for value in [minimum, maximum, -middle, middle, -1, 0] {
                writeln!(main, "    if test_{name}({value}) == false {{ return 1 }}").unwrap();
                if order == "big" {
                    expected.extend_from_slice(&value.to_be_bytes()[8 - width..]);
                } else {
                    expected.extend_from_slice(&value.to_le_bytes()[..width]);
                }
            }
        }
    }
    source.push_str(&main);
    source.push_str("    0\n}\n");
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        for args in [&["build"][..], &["check", "--replay-only"][..]] {
            succeed(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args)
                    .output()
                    .unwrap(),
            );
        }
        assert_eq!(
            succeed(
                Command::new(package.join("build/aarch64-apple-darwin/signed-byte-order"))
                    .output()
                    .unwrap()
            ),
            expected
        );
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}
