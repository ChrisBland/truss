use super::*;

const MANIFEST: &str = include_str!("../fixtures/call-accounting/package.truss");
const SOURCE: &str = include_str!("../fixtures/call-accounting/main.truss");

#[test]
fn both_compilers_sum_actual_direct_returns_and_replay() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let offered = SOURCE.replace(
        "acknowledged = acknowledged + count",
        "acknowledged = acknowledged + 2",
    );
    let unrelated = SOURCE.replacen("sum_returns(write_chunk)", "sum_returns(forward)", 1);
    assert_ne!(SOURCE, offered);
    assert_ne!(SOURCE, unrelated);

    for (stage, compiler) in [
        ("bootstrap", bootstrap),
        ("self-hosted", self_hosted.as_path()),
    ] {
        let package = fixture.0.join(stage);
        fs::create_dir(&package).unwrap();
        fs::write(package.join("package.truss"), MANIFEST).unwrap();
        let entry = package.join("main.truss");
        fs::write(&entry, SOURCE).unwrap();

        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/return-sum"),
        )));

        fs::write(&entry, &offered).unwrap();
        let fresh = run(&["check", "--diagnostic-format=json"]);
        assert_rejected(&fresh, &["proof.postcondition", "proof.unestablished"]);
        let replay = run(&["check", "--diagnostic-format=json", "--replay-only"]);
        assert_rejected(&replay, &["proof.stale-evidence", "proof.unestablished"]);

        fs::write(&entry, &unrelated).unwrap();
        let wrong_operation = run(&["check", "--diagnostic-format=json"]);
        assert_rejected(
            &wrong_operation,
            &["source.11", "source.elaboration", "source.malformed"],
        );
    }
}

#[test]
fn both_compilers_sum_erased_result_lengths_and_replay() {
    const CAPTURE_SOURCE: &str = r#"
enum Outcome { Complete, Stopped }

function offer(input: &Slice<UInt8>, accepted: UInt64) -> Outcome effects { read(input) }
    requires accepted <= input.len
    ensures erased_byte_result(bytes, accepted, match result {
        Complete => accepted == input.len,
        Stopped => accepted < input.len,
    })
{
    proof { assert capture_bytes(bytes, byte_window(input, 0, accepted)) }
    if accepted == input.len { Complete } else { Stopped }
}

function collect() -> UInt8
    ensures erased_byte_result(total, sum_captured_lengths(offer), result == 0
        and calls(offer) == 2 and sum_captured_lengths(offer) == 3)
{
    let mutable row: UInt64 = 0
    let mutable acknowledged: UInt64 = 0
    proof { assert capture_bytes(total, arbitrary_bytes(0)) }
    while row < 2
        invariant row <= 2 and calls(offer) == row
        invariant if row == 0 { acknowledged == 0 } else {
            if row == 1 { acknowledged == 1 } else { acknowledged == 3 }
        }
        invariant sum_captured_lengths(offer) == acknowledged
        invariant capture_extent(total, sum_captured_lengths(offer))
        decreases 2 - row
    {
        let count = row + 1
        with_erased(offer(&"ab", count), erased_out(part));
        proof {
            assert captured_length(part) == count
            assert capture_bytes(previous, captured_bytes(total))
            assert capture_bytes(total, byte_concat(
                byte_window(captured_bytes(previous), 0, captured_length(previous)),
                byte_window(captured_bytes(part), 0, count)))
            assert same_sequence(byte_window(captured_bytes(total), 0, captured_length(total)),
                byte_concat(byte_window(captured_bytes(previous), 0, captured_length(previous)),
                    byte_window(captured_bytes(part), 0, count)))
        }
        acknowledged = acknowledged + count
        row = row + 1
    }
    proof { assert sum_captured_lengths(offer) == 3 }
    0
}

function ordinary() -> UInt64 { 0 }

function main() -> UInt8 {
    let result = with_erased(collect(), erased_out(total))
    proof { assert captured_length(total) == 3 }
    result
}
"#;
    let wrong_sum = CAPTURE_SOURCE.replace(
        "assert sum_captured_lengths(offer) == 3",
        "assert sum_captured_lengths(offer) == 4",
    );
    let missing_capture = CAPTURE_SOURCE.replace(
        "assert captured_length(total) == 3",
        "assert sum_captured_lengths(ordinary) == 0",
    );
    let ordered = "assert capture_bytes(total, byte_concat(\n                byte_window(captured_bytes(previous), 0, captured_length(previous)),\n                byte_window(captured_bytes(part), 0, count)))";
    let reversed = "assert capture_bytes(total, byte_concat(\n                byte_window(captured_bytes(part), 0, count),\n                byte_window(captured_bytes(previous), 0, captured_length(previous))))";
    let wrong_order = CAPTURE_SOURCE.replace(ordered, reversed);
    assert_ne!(CAPTURE_SOURCE, wrong_sum);
    assert_ne!(CAPTURE_SOURCE, missing_capture);
    assert_ne!(CAPTURE_SOURCE, wrong_order);

    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    for (stage, compiler) in [("bootstrap", bootstrap), ("self-hosted", &self_hosted)] {
        let package = fixture.0.join(stage);
        fs::create_dir(&package).unwrap();
        fs::write(package.join("package.truss"), MANIFEST).unwrap();
        let entry = package.join("main.truss");
        fs::write(&entry, CAPTURE_SOURCE).unwrap();

        let run = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .env("PATH", "/nonexistent")
                    .args(args),
            )
        };
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/return-sum"),
        )));

        fs::write(&entry, &wrong_sum).unwrap();
        let fresh = run(&["check", "--diagnostic-format=json"]);
        assert_rejected(&fresh, &["proof.assertion"]);
        let replay = run(&["check", "--diagnostic-format=json", "--replay-only"]);
        assert_rejected(&replay, &["proof.stale-evidence", "proof.assertion"]);

        fs::write(&entry, &wrong_order).unwrap();
        let rejected_order = run(&["check", "--diagnostic-format=json"]);
        assert_rejected(&rejected_order, &["proof.assertion"]);

        fs::write(&entry, &missing_capture).unwrap();
        let invalid = run(&["check", "--diagnostic-format=json"]);
        assert_rejected(&invalid, &["source.11", "source.elaboration"]);
    }
}
