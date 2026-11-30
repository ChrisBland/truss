use super::*;
use std::{fmt::Write, os::unix::process::ExitStatusExt};

#[derive(Clone, Copy, Debug)]
enum Arithmetic {
    Add,
    Subtract,
    Multiply,
}

impl Arithmetic {
    fn source(self) -> (&'static str, &'static str) {
        match self {
            Self::Add => ("+", "checked_add"),
            Self::Subtract => ("-", "checked_subtract"),
            Self::Multiply => ("*", "checked_multiply"),
        }
    }

    fn exact(self, left: u8, right: u8) -> Option<u8> {
        let (left, right) = (i32::from(left), i32::from(right));
        let value = match self {
            Self::Add => left + right,
            Self::Subtract => left - right,
            Self::Multiply => left * right,
        };
        u8::try_from(value).ok()
    }
}

#[derive(Clone, Copy, Debug)]
enum Guard {
    And,
    Or,
}

#[derive(Clone, Copy, Debug)]
struct Case {
    arithmetic: Arithmetic,
    guard: Guard,
    checked: bool,
}

fn cases() -> Vec<Case> {
    let mut cases = Vec::new();
    for arithmetic in [Arithmetic::Add, Arithmetic::Subtract, Arithmetic::Multiply] {
        for guard in [Guard::And, Guard::Or] {
            for checked in [false, true] {
                cases.push(Case {
                    arithmetic,
                    guard,
                    checked,
                });
            }
        }
    }
    cases
}

// The stderr effect makes markers before a trapping exit observable.
const SUPPORT: &str = r#"
function traced(value: UInt8, marker: UInt8) -> UInt8 effects { write_stderr } {
    write_error_byte(marker)
    value
}

function test_gate(value: UInt8, marker: UInt8) -> Bool effects { write_stderr } {
    traced(value, marker) != 0
}

function finish(owner: Storage<UInt8>) -> () effects { host_io, write_stderr } {
    write_error_byte('D')
    release_storage(owner)
}

function increment(value: UInt8) -> UInt16
    ensures to_natural(result) == to_natural(value) + 1
    terminates
{
    UInt16(value) + 1
}
"#;

fn source(cases: &[Case]) -> String {
    let mut program = SUPPORT.to_owned();
    for (index, case) in cases.iter().enumerate() {
        let (symbol, checked_function) = case.arithmetic.source();
        let guard = match case.guard {
            Guard::And => "and",
            Guard::Or => "or",
        };
        let value = if case.checked {
            format!(
                "match {checked_function}(traced(left, 'L'), traced(right, 'R')) {{ \
                 Success(value) => value, Error(_) => {{ write_error_byte('E'); 211 }}, }}"
            )
        } else {
            format!("traced(left, 'L') {symbol} traced(right, 'R')")
        };
        writeln!(
            program,
            "function run_{index}(destination: &mutable Slice<UInt8>, suffix: &Slice<UInt8>,\n\
             at: UInt8, gate: UInt8, left: UInt8, right: UInt8) -> ()\n\
             effects {{ read(destination), write(destination), read(suffix), write_stderr }}\n\
             {{\n\
             if test_gate(gate, 'G') {guard} test_gate(right, 'S') {{\n\
                 destination[UnsignedWord(traced(at, 'I'))] = {value}\n\
             }}\n\
             write_error_byte(destination[0]); write_error_byte(destination[1]);\n\
             write_error_byte(suffix[0]); write_error_byte(suffix[1]);\n\
             }}"
        )
        .unwrap();
    }
    program.push_str(
        r#"
function main() -> UInt8 effects { host_io, read_stdin, write_stderr } {
    let choice = UInt8(read_byte())
    let at = UInt8(read_byte())
    let gate = UInt8(read_byte())
    let left = UInt8(read_byte())
    let right = UInt8(read_byte())
    let status = UInt8(increment(36))
    let allocated = match allocate<UInt8>(1) {
        Success(owner) => owner,
        Error(_) => { return 254 },
    }
    let moved = allocated
    defer finish(moved)
    let mutable backing: [UInt8; 4] = [17, 19, 23, 29]
"#,
    );
    for index in 0..cases.len() {
        writeln!(
            program,
            "if choice == {index} {{\n\
                 run_{index}(&mutable backing[0..2], &backing[2..4], at, gate, left, right)\n\
                 return status\n\
             }}"
        )
        .unwrap();
    }
    program.push_str("255\n}\n");
    program
}

#[derive(Debug)]
enum Termination {
    Returned,
    Trapped,
}

fn expected(case: Case, [index, gate, left, right]: [u8; 4]) -> (Termination, Vec<u8>) {
    // Compare the whole observable trace so reorderings cannot be hidden by a
    // commutative operation or by a later overwrite of the destination.
    let mut trace = vec![b'G'];
    let evaluate_right = match case.guard {
        Guard::And => gate != 0,
        Guard::Or => gate == 0,
    };
    let take_store = if evaluate_right {
        trace.push(b'S');
        right != 0
    } else {
        gate != 0
    };

    let mut bytes = [17, 19, 23, 29];
    if take_store {
        trace.push(b'I');
        if index >= 2 {
            return (Termination::Trapped, trace);
        }
        trace.extend(b"LR");
        bytes[usize::from(index)] = match case.arithmetic.exact(left, right) {
            Some(value) => value,
            None if case.checked => {
                trace.push(b'E');
                211
            }
            None => return (Termination::Trapped, trace),
        };
    }
    trace.extend(bytes);
    trace.push(b'D');
    (Termination::Returned, trace)
}

#[test]
fn generated_cases_agree_with_the_edition_oracle_across_effects_and_traps() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let cases = cases();
    let generated = source(&cases);
    // Destination index, guard input, left operand, right operand.
    let inputs = [
        [0, 0, 17, 0],
        [0, 1, 5, 0],
        [1, 0, 255, 1],
        [0, 1, 255, 1],
        [1, 1, 1, 2],
        [0, 1, 16, 16],
        [2, 1, 255, 1],
        [255, 0, 7, 9],
    ];
    for (stage, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        let name = format!("generated-edition-{stage}");
        let package = fixture.0.join(&name);
        fs::create_dir(&package).unwrap();
        fs::write(
            package.join("package.truss"),
            format!("package \"{name}\" {{}}\n"),
        )
        .unwrap();
        let entry = package.join("main.truss");
        fs::write(&entry, &generated).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(run(&["check"]));
        succeed(run(&["build"]));
        let build = package.join("build/aarch64-apple-darwin");
        assert!(fs::metadata(build.join(".proof-cache")).unwrap().len() > 12);
        succeed(run(&["check", "--replay-only"]));

        let image = build.join(name);
        for (selector, case) in cases.iter().copied().enumerate() {
            for input in inputs {
                let (termination, trace) = expected(case, input);
                let [index, gate, left, right] = input;
                let output = fixture.compile(
                    &image,
                    &[u8::try_from(selector).unwrap(), index, gate, left, right],
                );
                let description = format!("{stage}, case {case:?}, input {input:?}");
                match termination {
                    Termination::Returned => {
                        assert_eq!(output.status.code(), Some(37), "{description}: {output:?}")
                    }
                    Termination::Trapped => {
                        assert_eq!(output.status.signal(), Some(5), "{description}: {output:?}")
                    }
                }
                assert!(output.stdout.is_empty(), "{description}: {output:?}");
                assert_eq!(output.stderr, trace, "{description}");
            }
        }

        for start in 0..2 {
            let overlap = generated.replace(
                "&backing[2..4]",
                &format!("&backing[{start}..{}]", start + 2),
            );
            fs::write(&entry, overlap).unwrap();
            assert_rejected(&run(&["check"]), &["borrow", "alias"]);
            assert_rejected(&run(&["build", "-o", "rejected"]), &["borrow", "alias"]);
            assert!(!package.join("rejected").exists());
        }
    }
}
