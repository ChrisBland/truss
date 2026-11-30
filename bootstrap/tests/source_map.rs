#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

#[path = "support/compiler_package.rs"]
mod compiler_package;
#[path = "support/process.rs"]
mod process_support;

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::Duration,
};

use process_support::{assert_rejected, bounded_output, bounded_output_for};
use truss::digest::sha256;

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn truss(compiler: &Path, root: &Path, action: &str) -> Command {
    let mut command = Command::new(compiler);
    command
        .env("PATH", "/nonexistent")
        .current_dir(root)
        .arg(action);
    command
}

#[track_caller]
fn succeeded(output: Output) -> String {
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn maps_actual_c1_function_addresses_to_the_approved_declarations() {
    let fixture =
        Fixture(std::env::temp_dir().join(format!("truss-source-map-{}", std::process::id())));
    fs::create_dir(&fixture.0).unwrap();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compiler_package = fixture.0.join("compiler");
    let compiler = fixture.0.join("c1");
    compiler_package::copy_to(&compiler_package);
    succeeded(bounded_output(&mut truss(
        bootstrap,
        &compiler_package,
        "lock",
    )));
    succeeded(bounded_output_for(
        truss(bootstrap, &compiler_package, "build")
            .arg("-o")
            .arg(&compiler),
        Duration::from_secs(45),
    ));

    let package = fixture.0.join("app");
    fs::create_dir_all(package.join("math")).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "source-map" {
    requires ByteOrder from "truss/encoding/byte-order" version "1.0.0"
    bind ByteOrder to provider "truss/encoding/byte-order/inline" version "1.0.0"
}"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let arithmetic = package.join("math/helpers.truss");
    let source = "/* function misleading() -> UInt8 { 0 } */\n\n  function increment(value: UInt64) -> UInt64 { value + 1 }\nfunction unused() -> UInt8 { 42 }\n";
    fs::write(&arithmetic, source).unwrap();
    fs::write(
        package.join("main.truss"),
        r#"function identity<Value>(value: Value) -> Value { value }
function main() -> UInt8 imports W = ByteOrder {
    let bytes: [UInt8; 8] = [0; 8]
    if increment(identity<UInt64>(W.read_big_64(&bytes))) == 1 { 0 } else { 1 }
}
"#,
    )
    .unwrap();
    succeeded(bounded_output(&mut truss(bootstrap, &package, "lock")));
    let image = fixture.0.join("image");
    succeeded(bounded_output(
        truss(&compiler, &package, "build").arg("-o").arg(&image),
    ));
    succeeded(bounded_output(&mut Command::new(&image)));

    let symbolize = || {
        let mut command = truss(bootstrap, &package, "symbolize");
        command.arg("--image").arg(&image);
        command
    };
    let report = succeeded(bounded_output(&mut symbolize()));
    assert!(
        report.contains("\"schema\":\"truss-source-map-v1\""),
        "{report}"
    );
    assert!(report.contains(&format!(
        "\"image_sha256\":\"{}\"",
        sha256(&fs::read(&image).unwrap())
    )));
    assert!(report.contains("\"name\":\"identity<"), "{report}");
    assert!(report.contains("\"name\":\"read_big_64\",\"declaration\":{\"path\":\"packages/truss/encoding/byte-order/inline/1.0.0/inline_byte_order.truss\""), "{report}");
    assert!(!report.contains("\"name\":\"unused\""), "{report}");

    let marker = "\"name\":\"increment\",\"declaration\":{\"path\":\"math/helpers.truss\",\"line\":3,\"column\":3}";
    let prefix = report.split_once(marker).unwrap().0;
    let range = prefix.rsplit_once("{\"start\":").unwrap().1;
    let (start, end) = range.split_once(",\"end\":").unwrap();
    let start: usize = start.parse().unwrap();
    let end: usize = end.trim_end_matches(',').parse().unwrap();
    let lookup = succeeded(bounded_output(
        symbolize().args(["--text-offset", &format!("{:#x}", start + 4)]),
    ));
    assert!(
        lookup.contains(marker) && !lookup.contains("\"name\":\"main\""),
        "{lookup}"
    );
    assert_rejected(
        &bounded_output(symbolize().args(["--text-offset", &end.to_string()])),
        &["outside the source-mapped function bodies"],
    );
    assert_rejected(
        &bounded_output(symbolize().args(["--text-offset", "1"])),
        &["aligned to a four-byte ARM64 instruction"],
    );

    fs::write(
        arithmetic,
        format!("{source}\n// This changes the approved source snapshot.\n"),
    )
    .unwrap();
    assert_rejected(
        &bounded_output(&mut symbolize()),
        &["source identity differs"],
    );
}

fn linked_text(image: &[u8]) -> &[u8] {
    let word = |offset| u32::from_le_bytes(image[offset..offset + 4].try_into().unwrap()) as usize;
    let mut command = 32;
    for _ in 0..word(16) {
        if word(command) == 0x19 {
            for section in 0..word(command + 64) {
                let at = command + 72 + 80 * section;
                if image[at..at + 7] == *b"__text\0" {
                    let size = u64::from_le_bytes(image[at + 40..at + 48].try_into().unwrap());
                    let offset = word(at + 48);
                    return &image[offset..offset + size as usize];
                }
            }
        }
        command += word(command + 4);
    }
    panic!("missing linked __text section");
}

#[test]
fn maps_linked_arithmetic_traps_to_the_exact_source_expression() {
    use std::os::unix::process::ExitStatusExt;

    let fixture =
        Fixture(std::env::temp_dir().join(format!("truss-trap-map-{}", std::process::id())));
    fs::create_dir(&fixture.0).unwrap();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compiler_package = fixture.0.join("compiler");
    compiler_package::copy_to(&compiler_package);
    succeeded(bounded_output(&mut truss(
        bootstrap,
        &compiler_package,
        "lock",
    )));
    let c1 = fixture.0.join("c1");
    let c2 = fixture.0.join("c2");
    for (compiler, destination) in [(bootstrap, &c1), (c1.as_path(), &c2)] {
        succeeded(bounded_output_for(
            truss(compiler, &compiler_package, "build")
                .arg("-o")
                .arg(destination),
            Duration::from_secs(45),
        ));
    }

    let source = r#"function calculate(numerator: UInt64, divisor: UInt64) -> UInt64 {
    let doubled = numerator + numerator
    let residual = numerator - numerator
    let product = doubled * numerator
    let remainder = product modulo numerator
    /* é */ let quotient = (product + remainder + residual) / divisor
    quotient
}
"#;
    let expression = "(product + remainder + residual) / divisor";
    let start = source.find(expression).unwrap();
    let end = start + expression.len();
    let expected_span =
        format!(r#""start":{start},"end":{end},"line":6,"column":28,"expression":"{expression}""#);
    for (name, compiler) in [("c0", bootstrap), ("c2", c2.as_path())] {
        let package = fixture.0.join(name.to_owned() + "-app");
        fs::create_dir_all(package.join("math")).unwrap();
        fs::write(package.join("package.truss"), r#"package "trap-map" {}"#).unwrap();
        let arithmetic = package.join("math/arithmetic.truss");
        fs::write(&arithmetic, source).unwrap();
        fs::write(
            package.join("main.truss"),
            r#"function one() -> UInt64 ensures result == 1 terminates { 1 }
function main() -> UInt8 {
    if calculate(one(), 2) != 1 { return 7 }
    if calculate(one(), 0) == 0 { 0 } else { 8 }
}
"#,
        )
        .unwrap();
        succeeded(bounded_output(&mut truss(bootstrap, &package, "lock")));

        let image = package.join("build/aarch64-apple-darwin/trap-map");
        let build = || {
            let mut command = truss(compiler, &package, "build");
            command.arg("--debug-traps");
            command
        };
        assert_rejected(&bounded_output(build().arg("--replay-only")), &["proof"]);
        succeeded(bounded_output(&mut build()));
        let image_bytes = fs::read(&image).unwrap();
        let execution = bounded_output(&mut Command::new(&image));
        assert_eq!(execution.status.signal(), Some(5), "{name}: {execution:?}");
        succeeded(bounded_output(build().arg("--replay-only")));
        assert_eq!(fs::read(&image).unwrap(), image_bytes, "{name}");

        let symbolize = || {
            let mut command = truss(bootstrap, &package, "symbolize");
            command.arg("--image").arg(&image);
            command
        };
        let report = succeeded(bounded_output(&mut symbolize()));
        let trap_report = report.split_once(r#""arithmetic_traps":["#).unwrap().1;
        for expression in [
            "numerator + numerator",
            "numerator - numerator",
            "doubled * numerator",
            "product modulo numerator",
            "product + remainder + residual",
        ] {
            assert!(
                trap_report.contains(&format!(r#""expression":"{expression}""#)),
                "{name}: {report}"
            );
        }
        let (before, _) = trap_report
            .split_once(&expected_span)
            .unwrap_or_else(|| panic!("{name}: {report}"));
        let record = before.rsplit_once(r#"{"offset":"#).unwrap().1;
        let offset: usize = record.split_once(',').unwrap().0.parse().unwrap();
        assert_eq!(
            &linked_text(&image_bytes)[offset..offset + 4],
            &0xd4200000u32.to_le_bytes()
        );
        let lookup = succeeded(bounded_output(
            symbolize().args(["--text-offset", &offset.to_string()]),
        ));
        assert!(lookup.contains(&expected_span), "{name}: {lookup}");
        assert!(
            lookup.contains(r#""name":"calculate","declaration":{"path":"math/arithmetic.truss","line":1,"column":1}"#),
            "{name}: {lookup}"
        );
        assert_eq!(
            lookup.matches(r#""expression":"#).count(),
            1,
            "{name}: {lookup}"
        );

        succeeded(bounded_output(
            truss(compiler, &package, "build").arg("--replay-only"),
        ));
        let ordinary = succeeded(bounded_output(&mut symbolize()));
        assert!(
            ordinary.contains(r#""name":"calculate""#),
            "{name}: {ordinary}"
        );
        assert!(
            !ordinary.contains(r#""arithmetic_traps""#),
            "{name}: {ordinary}"
        );

        succeeded(bounded_output(build().arg("--replay-only")));
        fs::write(
            &arithmetic,
            format!("{source}\n// A different source snapshot.\n"),
        )
        .unwrap();
        assert_rejected(
            &bounded_output(&mut symbolize()),
            &[
                "linked bootstrap evidence does not match",
                "source identity differs",
            ],
        );
    }
}
