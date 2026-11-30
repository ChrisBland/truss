use super::*;

const SOURCE: &str = r#"
record DecimalSplit { quotient: UInt64, digit: UInt8 }

function decimal_split(value: UInt64) -> DecimalSplit
    ensures 48 <= result.digit and result.digit <= 57
        and to_natural(value) + 48 == 10 * to_natural(result.quotient) + to_natural(result.digit)
    terminates
{
    let quotient = value / 10
    let residue = value - quotient * 10
    DecimalSplit { quotient: quotient, digit: UInt8(48 + residue) }
}

function seven(value: UInt16) -> UInt16
    ensures result < 7
    terminates
{
    let quotient = value / 7
    value - quotient * 7
}

function identity(value: UInt64) -> UInt64
    ensures result == value
    terminates
{
    value / 1
}

function main() -> UInt8 {
    let largest = decimal_split(18446744073709551615)
    let zero = decimal_split(0)
    if largest.quotient == 1844674407370955161 and largest.digit == 53
        and zero.quotient == 0 and zero.digit == 48 and seven(65535) == 1
        and identity(18446744073709551615) == 18446744073709551615 { 0 } else { 1 }
}
"#;

#[test]
fn constant_unsigned_quotient_reconstructs_the_full_width_decimal_digit() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("constant-quotient");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"constant-quotient\" {}\n",
    )
    .unwrap();
    let source = package.join("main.truss");
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        fs::write(&source, SOURCE).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/constant-quotient"),
        )));
        for (before, after) in [
            ("value / 10", "value / 11"),
            ("UInt8(48 + residue)", "UInt8(47 + residue)"),
        ] {
            assert_eq!(SOURCE.matches(before).count(), 1);
            fs::write(&source, SOURCE.replace(before, after)).unwrap();
            assert_rejected(&run(&["check"]), &["source verification failed"]);
        }
    }
}
