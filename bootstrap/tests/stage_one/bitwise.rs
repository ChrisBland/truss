use super::*;

#[test]
fn both_compilers_check_and_lower_fixed_width_bit_operations() {
    use std::os::unix::process::ExitStatusExt;

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("bits");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"bits\" {}").unwrap();
    let entry = package.join("main.truss");
    let source = r#"
function high_bit(value: UInt8, count: UnsignedWord) -> UInt8
    requires count < 8
    ensures result <= 255
    terminates
{
    shift_left(value, count)
}

function byte_at(bytes: &Slice<UInt8>) -> UInt8 effects { read(bytes) } { bytes[0] }

function main() -> UInt8 {
    let x = bitwise_or(byte_at(&[128]), UInt8(3))
    let low = bitwise_and(x, UInt8(15))
    if bitwise_xor(low, UInt8(1)) != 2 { return 1 }
    if bitwise_not(x) != 124 { return 2 }
    if high_bit(x, 7) != 128 { return 3 }
    if shift_right(UInt16(32768), 15) != 1 { return 4 }
    if shift_left(UInt64(9223372036854775809), 63) != 9223372036854775808 { return 5 }
    0
}
"#;
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let build = |tool: &Path, name| {
        let image = fixture.0.join(name);
        let output = Command::new(tool)
            .current_dir(&package)
            .args(["build", "-o"])
            .arg(&image)
            .output()
            .unwrap();
        (output, image)
    };
    for (tool, name) in [(c0, "c0-bits"), (compiler.as_path(), "c1-bits")] {
        let (output, image) = build(tool, name);
        succeed(output);
        succeed(Command::new(&image).output().unwrap());
        if tool == compiler {
            succeed(provider_cli(
                &package,
                "verify",
                &["--image".as_ref(), image.as_os_str()],
            ));
        }
    }

    fs::write(&entry, source.replace("count < 8", "count <= 8")).unwrap();
    for (tool, name) in [(c0, "c0-unsafe"), (compiler.as_path(), "c1-unsafe")] {
        let (output, _) = build(tool, name);
        assert!(!output.status.success(), "{output:?}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("source verification failed"));
    }

    fs::write(
        &entry,
        "function main() -> UInt8 { shift_left(UInt8(1), 8) }",
    )
    .unwrap();
    for (tool, name) in [(c0, "c0-shift-trap"), (compiler.as_path(), "c1-shift-trap")] {
        let (output, image) = build(tool, name);
        succeed(output);
        assert_eq!(Command::new(image).status().unwrap().signal(), Some(5));
    }
}

#[test]
fn both_compilers_check_same_unsigned_bit_operations() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("bit-congruence");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"bit-congruence\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/bit-congruence/main.truss");
    let mixed_sign = r#"function mixed_sign(raw: UInt8) -> NarrowWords
    ensures result.first == result.second
    terminates
{
    let signed = reinterpret_bits<Int8>(raw)
    NarrowWords {
        first: shift_right(raw, 1),
        second: reinterpret_bits<UInt8>(shift_right(signed, 1)),
    }
}

function main()"#;
    let controls = [
        (
            "second: bitwise_and(b, mask)",
            "second: bitwise_or(b, mask)",
        ),
        (
            "second: shift_right(b, second_count)",
            "second: shift_left(b, second_count)",
        ),
        (
            "UInt16(shift_left(b, count))",
            "shift_left(UInt16(b), count)",
        ),
        ("bytes[1] = 200", "bytes[0] = 200"),
        (
            "requires a == b and count < 8",
            "requires a == b and count <= 8",
        ),
        (" and first_count == second_count", ""),
        ("function main()", mixed_sign),
    ];
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    for tool in [c0, stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(tool)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/bit-congruence"),
        )));
        for (before, after) in controls {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            let result = run(&["check"]);
            assert_rejected(&result, &["source verification failed"]);
            assert!(!String::from_utf8_lossy(&result.stderr).contains("budget"));
        }
    }
}
