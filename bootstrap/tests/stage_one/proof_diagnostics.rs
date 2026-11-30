use super::*;
use std::{fmt::Write, ops::Range};

#[test]
fn both_compilers_bind_erased_result_extents_to_final_call_aggregates() {
    const SOURCE: &str = r#"
enum Outcome { Full, Stopped(UInt64) }

function known_count(input: &Slice<UInt8>) -> UInt64 effects { read(input) }
    ensures result <= input.len
{
    input.len
}

function snapshot(input: &Slice<UInt8>) -> Outcome effects { read(input) }
    ensures erased_byte_result(acknowledged, sum_returns(known_count), match result {
        Full => calls(known_count) == 1
            and sum_returns(known_count) == input.len
            and same_sequence(byte_window(captured_bytes(acknowledged), 0, input.len), byte_window(input, 0, input.len)),
        Stopped(count) => count < input.len and calls(known_count) == 1
            and sum_returns(known_count) == count
            and same_sequence(byte_window(captured_bytes(acknowledged), 0, count), byte_window(input, 0, count)),
    })
{
    let count = known_count(input)
    proof { assert capture_bytes(acknowledged, byte_window(input, 0, count)) }
    if count < input.len { return Stopped(count) }
    Full
}

function check_snapshot(input: &Slice<UInt8>) -> UInt8 effects { read(input) }
    requires 0 < input.len
{
    match with_erased(snapshot(input), erased_out(acknowledged)) {
        Full => {
            proof { assert captured_length(acknowledged) == input.len }
            0
        },
        Stopped(_) => 1,
    }
}

function main() -> UInt8 { check_snapshot(&"a") }
"#;
    const CORRECT: &str = "assert captured_length(acknowledged) == input.len";
    const INCORRECT: &str = "assert captured_length(acknowledged) == 0";

    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for (stage, compiler) in [("bootstrap", bootstrap), ("self-hosted", &stage_one)] {
        let package = fixture.0.join(stage);
        fs::create_dir(&package).unwrap();
        fs::write(
            package.join("package.truss"),
            "package \"erased-result-extent\" {}\n",
        )
        .unwrap();
        let entry = package.join("main.truss");
        fs::write(&entry, SOURCE).unwrap();
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(invoke(&["lock"]));
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/erased-result-extent"),
        )));

        // The published extent is the final return sum, even when the caller
        // only inspects it inside the successful result arm.
        assert_eq!(SOURCE.matches(CORRECT).count(), 1);
        fs::write(&entry, SOURCE.replacen(CORRECT, INCORRECT, 1)).unwrap();
        let rejected = invoke(&["check", "--diagnostic-format=json"]);
        assert_rejected(&rejected, &[r#""code":"proof.assertion""#]);
        let report = String::from_utf8(rejected.stderr).unwrap();
        let location = if stage == "bootstrap" {
            "check_snapshot"
        } else {
            INCORRECT
        };
        assert!(report.contains(location), "{stage}: {report}");
    }
}

const ARENA_BOUNDARIES: &str = r#"
function main() -> UInt8 effects { host_io } {
    let mutable engine = match workspace_words(PROOF_ENGINE_WORDS) {
        Success(owner) => owner, Error(_) => { return 1 },
    }
    defer release_storage(engine)
    let mutable flow = match proof_create_flow(8, 1, 0, 0) {
        Success(owner) => owner, Error(_) => { return 2 },
    }
    defer release_storage(flow)
    let mutable index: UnsignedWord = 0
    while index < PROOF_BYTES_ROOT_CAPACITY {
        if proof_bytes_new(&mutable flow, &mutable engine) == 0 { return 3 }
        index = index + 1
    }
    if engine[PROOF_FAILURE_KIND] != 0 or proof_bytes_new(&mutable flow, &mutable engine) != 0
        or engine[PROOF_FAILURE_KIND] != PROOF_BUDGET_FAILURE { return 4 }

    proof_reset_engine(&mutable engine)
    let zero = proof_term_constant(0, &mutable engine)
    let one = proof_term_constant(1, &mutable engine)
    let mutable range = ProofByteRange {
        destination: 1, start: zero, source: 2, offset: zero, length: one, kind: PROOF_RANGE_BYTES, guard: 0,
    }
    let quantity = proof_term_symbol(8, &mutable engine)
    range.guard = proof_compare(32, quantity, one, &mutable engine)
    if proof_bytes_add(&range, &mutable flow, &mutable engine) == false { return 5 }
    // Equivalent guards can have different predicate IDs. The opposite guard
    // and the same window of a different fact kind each use a separate row.
    range.guard = proof_compare(32, quantity, one, &mutable engine)
    if proof_bytes_add(&range, &mutable flow, &mutable engine) == false { return 5 }
    range.guard = proof_predicate_negate(range.guard, &mutable engine)
    if proof_bytes_add(&range, &mutable flow, &mutable engine) == false { return 5 }
    range.kind = PROOF_RANGE_ELEMENTS
    if proof_bytes_add(&range, &mutable flow, &mutable engine) == false
        or flow[proof_bytes_facts(&flow)] != 3 or engine[PROOF_BYTES_ENGINE + 2] != 3 { return 5 }
    // Another path may claim the same immutable row without inheriting the
    // other path's facts or charging the shared engine again.
    flow[proof_bytes_facts(&flow)] = 0
    if proof_bytes_add(&range, &mutable flow, &mutable engine) == false
        or flow[proof_bytes_facts(&flow)] != 1 or engine[PROOF_BYTES_ENGINE + 2] != 3 { return 5 }
    flow[proof_bytes_facts(&flow)] = 0
    range.kind = PROOF_RANGE_BYTES
    range.guard = 0
    index = 0
    while index < PROOF_BYTES_FLOW_CAPACITY {
        range.start = proof_term_constant(index, &mutable engine)
        if proof_bytes_add(&range, &mutable flow, &mutable engine) == false { return 5 }
        index = index + 1
    }
    // An independently constructed copy fits even when the path is full.
    range.start = proof_term_constant(index - 1, &mutable engine)
    if proof_bytes_add(&range, &mutable flow, &mutable engine) == false { return 5 }
    range.start = proof_term_constant(index, &mutable engine)
    if engine[PROOF_FAILURE_KIND] != 0 or proof_bytes_add(&range, &mutable flow, &mutable engine)
        or engine[PROOF_FAILURE_KIND] != PROOF_BUDGET_FAILURE { return 6 }
    proof_reset_engine(&mutable engine)
    flow[proof_bytes_facts(&flow)] = 0
    engine[PROOF_BYTES_ENGINE + 2] = PROOF_BYTES_FACT_CAPACITY
    if proof_bytes_add(&range, &mutable flow, &mutable engine)
        or engine[PROOF_FAILURE_KIND] != PROOF_BUDGET_FAILURE { return 7 }

    proof_reset_engine(&mutable engine)
    index = 0
    while index < PROOF_SEQUENCE_CAPACITY {
        let offset = proof_term_constant(index, &mutable engine)
        if proof_subsequence(PROOF_IMMUTABLE_SEQUENCE_BASE, offset, &mutable engine) == 0 { return 8 }
        index = index + 1
    }
    let same = proof_term_constant(0, &mutable engine)
    if proof_subsequence(PROOF_IMMUTABLE_SEQUENCE_BASE, same, &mutable engine) == 0
        or engine[PROOF_FAILURE_KIND] != 0 { return 9 }
    let extra = proof_term_constant(index, &mutable engine)
    if proof_subsequence(PROOF_IMMUTABLE_SEQUENCE_BASE, extra, &mutable engine) != 0
        or engine[PROOF_FAILURE_KIND] != PROOF_BUDGET_FAILURE { return 10 }
    proof_reset_engine(&mutable engine)
    index = 0
    while index < PROOF_SEQUENCE_CAPACITY {
        if proof_remember_sequence(PROOF_IMMUTABLE_SEQUENCE_BASE, index, 8, 1, &mutable engine) == false { return 11 }
        index = index + 1
    }
    if engine[PROOF_FAILURE_KIND] != 0
        or proof_remember_sequence(PROOF_IMMUTABLE_SEQUENCE_BASE, index, 8, 1, &mutable engine)
        or engine[PROOF_FAILURE_KIND] != PROOF_BUDGET_FAILURE { return 12 }

    proof_reset_engine(&mutable engine)
    let mutable queue: [UnsignedWord; 4] = [0; 4]
    let mutable path = ProofValuePath { next: 0, pending: 0, premises: 0 }
    if proof_value_push(&mutable queue, &mutable path, 1, &mutable engine) == false
        or engine[PROOF_FAILURE_KIND] != 0 { return 13 }
    if proof_value_push(&mutable queue, &mutable path, 1, &mutable engine)
        or engine[PROOF_FAILURE_KIND] != PROOF_BUDGET_FAILURE { return 14 }
    proof_reset_engine(&mutable engine)
    let symbol = proof_term_symbol(8, &mutable engine)
    let mutable rows: [UnsignedWord; LINEAR_ROW_WORDS] = [0; LINEAR_ROW_WORDS]
    path.premises = LINEAR_ROWS
    if proof_value_add_row(&mutable engine, &mutable rows, &mutable path, symbol, 0) != 3
        or engine[PROOF_FAILURE_KIND] != PROOF_BUDGET_FAILURE { return 15 }

    // Arithmetic failure is not a policy budget, even in the same helper.
    proof_reset_engine(&mutable engine)
    let minimum = proof_term_integer(ProofInteger { low: 0, high: PROOF_SIGN_BIT, valid: true }, &mutable engine)
    path.premises = 0
    if proof_value_add_row(&mutable engine, &mutable rows, &mutable path, minimum, 2) != 2
        or engine[PROOF_FAILURE_KIND] != 0 { return 16 }
    let mutable certificate: [UnsignedWord; 1] = [0; 1]
    let goal: [UnsignedWord; LINEAR_ROW_WORDS] = [0; LINEAR_ROW_WORDS]
    let budget = linear_derive(&rows, 0, &goal, 0, &mutable certificate)
    if budget.status != LINEAR_DERIVATION_BUDGET { return 17 }
    let invalid = linear_derive(&rows, LINEAR_ROWS + 1, &goal, 0, &mutable certificate)
    if invalid.status != 2 { return 18 }

    proof_reset_engine(&mutable engine)
    let mutable full_rows: [UnsignedWord; PROOF_VALUE_PREMISE_WORDS] = [0; PROOF_VALUE_PREMISE_WORDS]
    let mutable negative_goal: [UnsignedWord; LINEAR_ROW_WORDS] = [0; LINEAR_ROW_WORDS]
    index = 0
    while index < LINEAR_ROWS {
        linear_set_coefficient(&mutable full_rows, index, 0, proof_integer(index));
        linear_set_coefficient(&mutable full_rows, index, 1, proof_integer(1));
        index = index + 1
    }
    linear_set_coefficient(&mutable negative_goal, 0, 1, proof_integer_negate(proof_integer(1)));
    if proof_value_affine_implies(&full_rows, LINEAR_ROWS, &negative_goal, 1, &mutable engine)
        or engine[PROOF_FAILURE_KIND] != PROOF_BUDGET_FAILURE { return 22 }

    // Optional optimization exhaustion must leave ordinary proof diagnostics alone.
    proof_reset_engine(&mutable engine)
    let dividend = proof_term_symbol(8, &mutable engine)
    let divisor = proof_term_constant(2, &mutable engine)
    engine[0] = PROOF_VALUE_TERM_CAPACITY - 1
    if proved_modulo_mask_width(8, dividend, divisor, &flow, &mutable engine) != 0
        or engine[PROOF_FAILURE_KIND] != 0 { return 19 }
    engine[PROOF_FAILURE_KIND] = 41
    engine[PROOF_FAILURE_TOKEN] = 17
    if proved_modulo_mask_width(8, dividend, divisor, &flow, &mutable engine) != 0
        or engine[PROOF_FAILURE_KIND] != 41 or engine[PROOF_FAILURE_TOKEN] != 17 { return 20 }
    proof_reset_engine(&mutable engine)
    let false_goal = proof_predicate_constant(false, &mutable engine)
    let facts: [UnsignedWord; 1] = [0]
    if proof_prove(false_goal, true, &facts[0..0], &flow, &mutable engine)
        or engine[PROOF_FAILURE_KIND] != 0 { return 21 }

    proof_budget_exhausted(&mutable engine);
    if proof_record_failure(&mutable engine, PROOF_LOOP_INVARIANT_BACK_FAILURE, 17, 22)
        or engine[PROOF_FAILURE_KIND] != PROOF_BUDGET_FAILURE
        or engine[PROOF_FAILURE_TOKEN] != 17 or engine[PROOF_FAILURE_END_TOKEN] != 0 { return 23 }
    0
}
"#;

#[test]
fn both_compilers_distinguish_proof_arena_budgets_from_arithmetic_and_false_goals() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("proof-arenas");
    compiler_package::copy_to(&package);
    let main = package.join("main.truss");
    let original = fs::read_to_string(&main).unwrap().replacen(
        "function main()",
        "function compiler_entry()",
        1,
    );
    fs::write(&main, format!("{original}\n{ARENA_BOUNDARIES}")).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for (name, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        let image = fixture.0.join(name);
        succeed(bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image),
        ));
        succeed(bounded_output(&mut Command::new(image)));
    }
}

#[test]
fn self_hosted_reports_source_budget_exhaustion_without_relabeling_false_claims() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("source-proof-budget");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"source-proof-budget\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    succeed(provider_cli(&package, "lock", &[]));
    let mut regions = String::new();
    for id in 0..65 {
        writeln!(regions, "let region{id} = reserve(1); release(region{id})").unwrap();
    }
    let byte_roots = format!(
        r#"
external function reserve(size: UnsignedWord) -> ByteRegion effects {{ host_io }} = "memory_map";
external function release(owner: ByteRegion) -> () effects {{ host_io }} = "memory_unmap";
function many(input: &Slice<UInt8>) -> UInt8 effects {{ host_io, read(input) }}
    ensures same_bytes(input, 0, old(input), 0, 0)
{{ {regions} 0 }}
function main() -> UInt8 {{ 0 }}
"#
    );
    fs::write(&entry, byte_roots).unwrap();
    let image = package.join("must-not-be-published");
    assert_rejected(
        &bounded_output(
            Command::new(&stage_one)
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image),
        ),
        &["proof-search budget"],
    );
    assert!(
        !image.exists(),
        "an exhausted proof budget published an image"
    );
    fs::write(
        &entry,
        "function main() -> UInt8 ensures result == 1 { 0 }\n",
    )
    .unwrap();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let output = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
        assert_rejected(
            &output,
            &[
                "postcondition is not established",
                "source verification failed to establish",
            ],
        );
        assert!(!String::from_utf8_lossy(&output.stderr).contains("budget"));
    }
}

fn assert_loop_json(
    output: Output,
    code: &str,
    message: &str,
    file: &str,
    primary: (Range<usize>, (usize, usize)),
    guard: (Range<usize>, (usize, usize)),
    goal: &str,
) {
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    let span_json = |(Range { start, end }, (line, column)): (Range<usize>, (usize, usize))| {
        format!(
            "{{\"file\":\"{file}\",\"start\":{start},\"end\":{end},\"line\":{line},\"column\":{column}}}"
        )
    };
    let primary = span_json(primary);
    let guard = span_json(guard);
    let goal = if goal.is_empty() {
        "null".to_owned()
    } else {
        format!("\"{}\"", goal.replace('"', "\\\"").replace('\n', "\\u000a"))
    };
    assert_eq!(
        String::from_utf8(output.stderr).unwrap(),
        format!(
            "{{\"code\":\"proof.{code}\",\"message\":\"{message}\",\"primary\":{primary},\"related\":[{guard}],\"goal\":{goal}}}\n"
        )
    );
}

#[test]
fn both_compilers_identify_the_failed_loop_clause() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("loop-diagnostics");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"loop-diagnostics\" {}\n",
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        "function main() -> UInt8 { 0 }\n",
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let check = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .arg("check")
                .args(args),
        )
    };
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let rejects_with = |source: &str, expected: &str| {
        fs::write(package.join("worker.truss"), source).unwrap();
        let output = check(&stage_one, &[]);
        assert!(!output.status.success());
        assert_eq!(String::from_utf8_lossy(&output.stderr), expected);
    };
    for (clauses, (line, column), code, diagnosis, goal) in [
        (
            "invariant left == 0\n        decreases left",
            (4, 9),
            "loop-invariant-entry",
            "loop invariant is not established at entry",
            "invariant left == 0",
        ),
        (
            "invariant left <= 1\n        invariant left == 1\n        decreases left",
            (5, 9),
            "loop-invariant-back",
            "loop invariant is not preserved",
            "invariant left == 1",
        ),
        (
            "invariant left <= 1\n        decreases 0 - to_natural(left)",
            (5, 9),
            "loop-measure-negative",
            "loop decreases measure may be negative",
            "decreases 0 - to_natural(left)",
        ),
        (
            "invariant left <= 1\n        decreases 1",
            (5, 9),
            "loop-measure-not-decreasing",
            "loop decreases measure does not strictly decrease",
            "decreases 1",
        ),
        (
            "invariant left <= 1",
            (3, 5),
            "loop-measure-missing",
            "terminating function needs a decreases clause on reachable loops",
            "",
        ),
    ] {
        let source = format!(
            "function countdown() -> UInt8 terminates {{\n    let mutable left: UInt8 = 1\n    while left > 0\n        {clauses}\n    {{ left = left - 1 }}\n    left\n}}\n"
        );
        let mut expected = format!(
            "truss: worker.truss:{line}:{column}: source verification failed: {diagnosis}\n"
        );
        if !goal.is_empty() {
            writeln!(expected, "  {goal}").unwrap();
        }
        rejects_with(&source, &expected);
        let start = source
            .find(if goal.is_empty() { "while" } else { goal })
            .unwrap();
        let guard = "left > 0";
        let guard_start = source.find(guard).unwrap();
        let bootstrap_diagnosis = if code == "loop-measure-negative" {
            "loop decreases measure can be negative"
        } else {
            diagnosis
        };
        let bootstrap_message =
            format!("source verification failed: countdown: {bootstrap_diagnosis}");
        assert_eq!(
            String::from_utf8(check(bootstrap, &[]).stderr).unwrap(),
            format!("truss: {bootstrap_message}\n")
        );
        let self_hosted_message = format!("source verification failed: {diagnosis}");
        for (compiler, message) in [
            (bootstrap, bootstrap_message.as_str()),
            (stage_one.as_path(), self_hosted_message.as_str()),
        ] {
            assert_loop_json(
                check(compiler, &["--diagnostic-format=json"]),
                code,
                message,
                "worker.truss",
                (start..start + goal.len(), (line, column)),
                (guard_start..guard_start + guard.len(), (3, 11)),
                goal,
            );
        }
    }

    // The failing clause starts beyond the diagnostic excerpt limit of 240
    // bytes from the first clause. Its location and excerpt are still exact.
    for (bad, diagnosis) in [
        ("left == 0", "loop invariant is not established at entry"),
        ("left == 1", "loop invariant is not preserved"),
    ] {
        let prefix = "        invariant left <= 1\n".repeat(12);
        let source = format!(
            "function countdown() -> UInt8 terminates {{\n    let mutable left: UInt8 = 1\n    while left > 0\n{prefix}        invariant {bad}\n        decreases left\n    {{ left = left - 1 }}\n    left\n}}\n"
        );
        rejects_with(
            &source,
            &format!(
                "truss: worker.truss:16:9: source verification failed: {diagnosis}\n  invariant {bad}\n"
            ),
        );
    }

    let typed_loop = r#"function overwrite(words: Storage<UInt16>) -> () effects { host_io }
    requires words.len > 0
{
    let mutable vector = words
    let mutable left: UInt8 = 1
    while left > 0
        invariant left <= 1
        invariant same_elements(vector, old(words))
    {
        vector[0] = 0
        left = left - 1
    }
    release_storage(vector)
}

"#;
    rejects_with(
        typed_loop,
        "truss: worker.truss:8:9: source verification failed: loop invariant is not preserved\n  invariant same_elements(vector, old(words))\n",
    );
    rejects_with(
        &typed_loop.replace("old(words)", "words"),
        "truss: worker.truss:8:9: value or field may be uninitialized after a move\n",
    );

    rejects_with(
        "function assertion(left: UInt8) -> UInt8 {\n    proof { assert left == 0 }\n    left\n}\n",
        "truss: worker.truss:2:13: source verification failed to prove this assertion\n  assert left == 0\n",
    );
}

#[test]
fn both_compilers_report_original_provider_clause_bytes() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("provider-loop-diagnostic");
    let contract = package.join("packages/example/rank/1.0.0");
    let provider = package.join("packages/example/rank-inline/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(provider.join("workers")).unwrap();
    fs::write(package.join("package.truss"), "package \"provider-loop-diagnostic\" {\n    requires Rank from \"example/rank\" version \"1.0.0\"\n    bind Rank to provider \"example/rank-inline\" version \"1.0.0\"\n}\n").unwrap();
    fs::write(
        package.join("main.truss"),
        "function main() -> UInt8 imports R = Rank { R.countdown() }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/rank\" {}\n",
    )
    .unwrap();
    fs::write(
        contract.join("rank.truss"),
        "contract Rank { function countdown() -> UInt8 terminates }\n",
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"example/rank-inline\" {}\n",
    )
    .unwrap();

    // The guard and clause spellings also occur in a comment. The comments
    // preceding the real spans distinguish byte columns from characters.
    let goal = "invariant /* \"été\" 🦀 */ left ==\n            1";
    let prefix = "            /* entrée 🦀 */ ";
    let guard = "(left /* limite 🌍 */\n            > 0)";
    let guard_prefix = "        while /* début 🌍 */ ";
    let source = format!(
        "/* {goal} {guard} */\nimplementation Inline of Rank {{\n    function countdown() -> UInt8 {{\n        let mutable left: UInt8 = 1\n{guard_prefix}{guard} /* excluded 🌍 */\n            invariant left <= 1\n{prefix}{goal} /* excluded 🌍 */\n            decreases left\n        {{ left = left - 1 }}\n        left\n    }}\n}}\n"
    );
    fs::write(provider.join("workers/control.truss"), &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let start = source.rfind(goal).unwrap();
    let guard_start = source.rfind(guard).unwrap();
    for (compiler, message) in [
        (
            Path::new(env!("CARGO_BIN_EXE_truss")),
            "source verification failed: countdown: loop invariant is not preserved",
        ),
        (
            stage_one.as_path(),
            "source verification failed: loop invariant is not preserved",
        ),
    ] {
        assert_loop_json(
            bounded_output(
                Command::new(compiler)
                    .current_dir(&package)
                    .args(["check", "--diagnostic-format=json"]),
            ),
            "loop-invariant-back",
            message,
            "packages/example/rank-inline/1.0.0/workers/control.truss",
            (start..start + goal.len(), (10, prefix.len() + 1)),
            (
                guard_start..guard_start + guard.len(),
                (7, guard_prefix.len() + 1),
            ),
            goal,
        );
    }
}

#[test]
fn both_compilers_report_the_failing_call_and_public_requirement() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("call-diagnostic");
    let contract = package.join("packages/example/bounds/1.0.0");
    let provider = package.join("packages/example/bounds-inline/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"call-diagnostic\" {\n    requires Bounds from \"example/bounds\" version \"1.0.0\"\n    bind Bounds to provider \"example/bounds-inline\" version \"1.0.0\"\n}\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/bounds\" {}\n",
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"example/bounds-inline\" {}\n",
    )
    .unwrap();
    let goal = "requires value >= /* été 🦀 */\n            32 and value <= 64";
    let clause_prefix = "        /* vérité 🦀 */ ";
    let interface = format!(
        "contract Bounds {{\n    function valid(value: UInt8) -> UInt8\n        requires value < 200\n{clause_prefix}{goal}\n        terminates\n}}\n"
    );
    fs::write(contract.join("bounds\".truss"), &interface).unwrap();
    fs::write(
        provider.join("module.truss"),
        "implementation Inline of Bounds { function valid(value: UInt8) -> UInt8 { value } }\n",
    )
    .unwrap();
    let call = "B.valid(/* entrée 🦀 */ 1)";
    let call_prefix = "    /* é 🦀 */ ";
    let caller =
        format!("function main() -> UInt8 imports B = Bounds {{\n{call_prefix}{call}\n}}\n");
    fs::write(package.join("main.truss"), &caller).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let run = |compiler: &Path, options: &[&str]| {
        let mut command = Command::new(compiler);
        command.current_dir(&package).arg("check").args(options);
        bounded_output(&mut command)
    };
    let check = |options: &[&str]| run(&stage_one, options);
    let human = check(&[]);
    assert_rejected(&human, &["call precondition is not established"]);
    let human = String::from_utf8(human.stderr).unwrap();
    assert!(
        human.contains(&format!("main.truss:2:{}", call_prefix.len() + 1)),
        "{human}"
    );
    assert!(
        human.contains(&format!(
            "packages/example/bounds/1.0.0/bounds\".truss:4:{}",
            clause_prefix.len() + 1
        )),
        "{human}"
    );
    assert!(human.contains(goal), "{human}");

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let bootstrap_message =
        "source verification failed: main: precondition of valid is not established";
    let human = run(bootstrap, &[]);
    assert_rejected(&human, &["precondition of valid is not established"]);
    assert_eq!(
        String::from_utf8(human.stderr).unwrap(),
        format!("truss: {bootstrap_message}\n")
    );

    let start = caller.find(call).unwrap();
    let end = start + call.len();
    let column = call_prefix.len() + 1;
    let clause_start = interface.find(goal).unwrap();
    let clause_end = clause_start + goal.len();
    let clause_column = clause_prefix.len() + 1;
    let quoted_goal = goal.replace('\n', "\\u000a");
    for (compiler, message) in [
        (bootstrap, bootstrap_message),
        (stage_one.as_path(), "call precondition is not established"),
    ] {
        let json = run(compiler, &["--diagnostic-format=json"]);
        assert_rejected(&json, &["proof.call-precondition"]);
        assert_eq!(
            String::from_utf8(json.stderr).unwrap(),
            format!(
                "{{\"code\":\"proof.call-precondition\",\"message\":\"{message}\",\"primary\":{{\"file\":\"main.truss\",\"start\":{start},\"end\":{end},\"line\":2,\"column\":{column}}},\"related\":[{{\"file\":\"packages/example/bounds/1.0.0/bounds\\\".truss\",\"start\":{clause_start},\"end\":{clause_end},\"line\":4,\"column\":{clause_column}}}],\"goal\":\"{quoted_goal}\",\"affine_facts\":[],\"goal_evaluation\":\"reduced-false\"}}\n"
            )
        );
    }

    fs::write(
        package.join("main.truss"),
        r#"function dispatch(value: UInt8) -> UInt8 imports B = Bounds {
    if value < 200 {
        if value <= 16 { value } else { B.valid(value) }
    } else { value }
}
function main() -> UInt8 { dispatch(17) }
"#,
    )
    .unwrap();
    let quoted_goal_field = format!(r#""goal":"{quoted_goal}""#);
    for compiler in [bootstrap, stage_one.as_path()] {
        let diagnostic = run(compiler, &["--diagnostic-format=json"]);
        assert_rejected(
            &diagnostic,
            &[
                r#""code":"proof.call-precondition""#,
                &quoted_goal_field,
                r#"{"constant":"199","terms":[{"symbol":0,"coefficient":"-1"}]}"#,
                r#"{"constant":"-17","terms":[{"symbol":0,"coefficient":"1"}]}"#,
                r#""goal_evaluation":"unestablished""#,
            ],
        );
        let reported = String::from_utf8(diagnostic.stderr).unwrap();
        assert!(!reported.contains(r#""constant":"31""#), "{reported}");
    }

    // The mathematical bound exceeds UInt64. Its decimal string must agree
    // with the affine checker rather than truncating to a single word.
    fs::write(
        package.join("main.truss"),
        r#"function needs(value: UInt64) -> UInt64
    requires value >= 16
{ value }

function dispatch(value: UInt64) -> UInt64
    requires to_natural(value) * 4294967296 <= 18446744073709551615 * 2
{ needs(value) }

function main() -> UInt8 { 0 }
"#,
    )
    .unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        assert_rejected(
            &run(compiler, &["--diagnostic-format=json"]),
            &[
                r#""code":"proof.call-precondition""#,
                r#"{"constant":"36893488147419103230","terms":[{"symbol":0,"coefficient":"-4294967296"}]}"#,
                r#""goal_evaluation":"unestablished""#,
            ],
        );
    }

    fs::write(
        package.join("main.truss"),
        caller.replace("*/ 1)", "*/ 32)"),
    )
    .unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        let accepted = run(compiler, &["--diagnostic-format=json"]);
        assert!(accepted.status.success(), "{accepted:?}");
        assert!(accepted.stderr.is_empty());
    }

    let replay_options = ["--diagnostic-format=json", "--replay-only"];
    let missing = check(&replay_options);
    assert_rejected(&missing, &[r#""code":"proof.missing-evidence""#]);
    assert!(
        !String::from_utf8(missing.stderr)
            .unwrap()
            .contains("goal_evaluation")
    );
    let build = package.join("build/aarch64-apple-darwin");
    fs::create_dir_all(&build).unwrap();
    fs::write(build.join(".proof-cache"), b"TRAFP\xff\0\0\0\0\0\0").unwrap();
    let invalid = check(&replay_options);
    assert_rejected(&invalid, &[r#""code":"proof.invalid-evidence""#]);
    assert!(
        !String::from_utf8(invalid.stderr)
            .unwrap()
            .contains("goal_evaluation")
    );
}

#[test]
fn both_compilers_distinguish_type_effect_and_loan_diagnostics() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("typed-source-diagnostics");
    fs::create_dir_all(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"typed-source-diagnostics\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, "function main() -> UInt8 { 0 }\n").unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let overlapping = r#"function copy(output: &mutable Slice<UInt8>, input: &Slice<UInt8>) -> ()
    effects { write(output), read(input) }
{ output[0] = input[0] }

function main() -> UInt8 {
    let mutable bytes: [UInt8; 2] = [4, 2]
    copy(&mutable bytes, &bytes)
    0
}
"#;
    let cases = [
        (
            "function main() -> UInt8 { true }\n",
            "type-mismatch",
            "expected Unsigned(8), got Bool",
            "type mismatch or integer literal out of range",
        ),
        (
            "function main() -> UInt8 { 256 }\n",
            "type-mismatch",
            "integer literal 256 does not fit Unsigned(8)",
            "type mismatch or integer literal out of range",
        ),
        (
            "function main() -> UInt8 { UInt8(true) }\n",
            "type-mismatch",
            "integer conversion requires an integer value",
            "invalid expression or statement",
        ),
        (
            "function main() -> UInt8 { write_byte(0); 0 }\n",
            "undeclared-effect",
            "write_byte requires a write_stdout effect",
            "undeclared effect or conflicting borrow",
        ),
        (
            "function first(bytes: &Slice<UInt8>) -> UInt8 { bytes[0] }\nfunction main() -> UInt8 { first(&[42]) }\n",
            "undeclared-effect",
            "slice access requires a declared read effect",
            "undeclared effect or conflicting borrow",
        ),
        (
            "function clear(bytes: &mutable Slice<UInt8>) -> () { bytes[0] = 0 }\nfunction main() -> UInt8 { let mutable bytes: [UInt8; 1] = [42]; clear(&mutable bytes); 0 }\n",
            "undeclared-effect",
            "slice access requires a declared write effect",
            "undeclared effect or conflicting borrow",
        ),
        (
            "function emit() -> () effects { write_stdout } { write_byte(0) }\nfunction main() -> UInt8 { emit(); 0 }\n",
            "undeclared-effect",
            "emit requires host I/O effects that the caller lacks",
            "undeclared effect or conflicting borrow",
        ),
        (
            overlapping,
            "loan-conflict",
            "call aliases an exclusive borrow",
            "undeclared effect or conflicting borrow",
        ),
    ];
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    for (source, code, bootstrap_text, self_hosted_text) in cases {
        fs::write(&entry, source).unwrap();
        for (compiler, message) in [
            (bootstrap, bootstrap_text),
            (stage_one.as_path(), self_hosted_text),
        ] {
            let image = package.join("must-not-be-published");
            let mut build = Command::new(compiler);
            build
                .current_dir(&package)
                .args(["build", "--diagnostic-format=json", "-o"])
                .arg(&image);
            let output = bounded_output(&mut build);
            assert!(!output.status.success(), "{output:?}");
            assert!(output.stdout.is_empty() && !image.exists(), "{output:?}");
            let report = String::from_utf8(output.stderr).unwrap();
            assert!(
                report.starts_with(&format!("{{\"code\":\"source.{code}\",\"message\":\"")),
                "{report}"
            );
            assert!(report.contains(message), "{report}");
            assert_eq!(report.lines().count(), 1, "{report}");

            let human = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
            assert_rejected(&human, &[message]);
        }
    }

    fs::write(
        &entry,
        overlapping.replace(
            "&mutable bytes, &bytes",
            "&mutable bytes[0..1], &bytes[1..2]",
        ),
    )
    .unwrap();
    for compiler in [bootstrap, stage_one.as_path()] {
        succeed(bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .args(["check", "--diagnostic-format=json"]),
        ));
    }
}

#[test]
fn both_compilers_replay_conjunction_of_published_guards() {
    let fixture = Fixture::new();
    let package = fixture.0.join("compound-guard-facts");
    let contract = package.join("packages/test/carry/1.0.0");
    let provider = package.join("packages/test/inline-carry/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    for (path, source) in [
        (
            package.join("package.truss"),
            include_str!("../fixtures/compound-guard-facts/package.truss"),
        ),
        (
            package.join("main.truss"),
            include_str!("../fixtures/compound-guard-facts/main.truss"),
        ),
        (
            contract.join("package.truss"),
            "package \"test/carry\" {}\n",
        ),
        (
            contract.join("module.truss"),
            include_str!("../fixtures/compound-guard-facts/contract.truss"),
        ),
        (
            provider.join("package.truss"),
            "package \"test/inline-carry\" {}\n",
        ),
        (
            provider.join("module.truss"),
            include_str!("../fixtures/compound-guard-facts/provider.truss"),
        ),
    ] {
        fs::write(path, source).unwrap();
    }
    succeed(provider_cli(&package, "lock", &[]));
    let self_hosted = fixture.stage_one();
    for compiler in [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ] {
        for args in [&["build"][..], &["check", "--replay-only"][..]] {
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            ));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/head-carry"),
        )));
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}

#[test]
fn both_compilers_replay_conditional_return_affine_facts() {
    let fixture = Fixture::new();
    let package = fixture.0.join("conditional-return");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"conditional-return\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/compound-guard-facts/conditional-return.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let self_hosted = fixture.stage_one();
    for compiler in [
        Path::new(env!("CARGO_BIN_EXE_truss")),
        self_hosted.as_path(),
    ] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .args(args)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package),
            )
        };
        let build = &["build"];
        let replay = &["build", "--replay-only"];
        succeed(invoke(build));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/conditional-return"),
        )));
        succeed(invoke(replay));

        for (before, after) in [
            (
                "let status = if scan.complete { Ready } else {",
                "let status = if scan.complete == false { Ready } else {",
            ),
            (
                "ensures result.consumed > 0 and result.consumed <= input.len",
                "ensures result.consumed < 0 and result.consumed <= input.len",
            ),
        ] {
            assert_eq!(source.matches(before).count(), 1);
            fs::write(&entry, source.replace(before, after)).unwrap();
            assert_rejected(&invoke(build), &["source verification failed"]);
            assert_rejected(&invoke(replay), &[]);
        }

        fs::write(&entry, source).unwrap();
        succeed(invoke(replay));
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}

#[test]
fn compound_call_facts_replay_only_for_their_live_values() {
    let fixture = Fixture::new();
    let package = fixture.0.join("compound-call-fact");
    let contract = package.join("packages/demo/trace/1.0.0");
    let provider = package.join("packages/demo/inline-trace/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/compound-call-fact/main.truss");
    for (path, content) in [
        (
            package.join("package.truss"),
            r#"package "compound-call-fact" {
    requires Trace from "demo/trace" version "1.0.0"
    bind Trace to provider "demo/inline-trace" version "1.0.0"
}"#,
        ),
        (entry.clone(), source),
        (contract.join("package.truss"), r#"package "demo/trace" {}"#),
        (
            contract.join("module.truss"),
            include_str!("../fixtures/compound-call-fact/contract.truss"),
        ),
        (
            provider.join("package.truss"),
            r#"package "demo/inline-trace" {}"#,
        ),
        (
            provider.join("module.truss"),
            include_str!("../fixtures/tracked-extraction/provider.truss"),
        ),
    ] {
        fs::write(path, content).unwrap();
    }
    succeed(provider_cli(&package, "lock", &[]));

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let image_root = package.join("build/aarch64-apple-darwin");
    let receipt = image_root.join(".proof-cache");
    let image = image_root.join("compound-call-fact");
    let read_current = source.replace(
        "check_partition(saved, first, second)",
        "check_partition(keys[at], first, second)",
    );
    assert_ne!(source, read_current);
    for compiler in [bootstrap, self_hosted.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        let check = ["check", "--diagnostic-format=json"];
        let replay = ["check", "--replay-only", "--diagnostic-format=json"];
        succeed(invoke(&["build"]));
        succeed(invoke(&replay));
        succeed(bounded_output(&mut Command::new(&image)));
        let retained = fs::read(&receipt).unwrap();

        let interval = "point < first or first < point and point < second or second < point";
        for changed in [
            source.replacen(
                interval,
                "point < first or first < point and point < second",
                1,
            ),
            source.replacen(interval, &format!("({interval}) == false"), 1),
            read_current.clone(),
        ] {
            assert_ne!(source, changed);
            fs::write(&entry, changed).unwrap();
            assert_rejected(&invoke(&check), &[r#""code":"proof.call-precondition""#]);
        }
        // The retained certificate must not prove the new read after an
        // overlapping store. This also exercises strict source reconstruction.
        let stale = invoke(&replay);
        assert_rejected(&stale, &[r#""code":"proof.stale-evidence""#]);
        if compiler == self_hosted.as_path() {
            let report = String::from_utf8(stale.stderr).unwrap();
            let call = "check_partition(keys[at], first, second)";
            let start = read_current.find(call).unwrap();
            let end = start + call.len();
            assert!(
                report.contains(&format!(
                    r#""primary":{{"file":"main.truss","start":{start},"end":{end},"#
                )),
                "{report}"
            );
            assert!(
                report.contains(&format!(r#""goal":"requires {interval}""#)),
                "{report}"
            );
        }

        if compiler == self_hosted.as_path() {
            // A well-formed, empty affine receipt has no derivation for the
            // lemma. The call may reuse a checked fact, but cannot mint one.
            assert_eq!(&retained[..8], b"TRAFP\x01\0\0");
            let mut empty = retained[..8].to_vec();
            empty.extend(0u32.to_le_bytes());
            fs::write(&receipt, empty).unwrap();
            assert_rejected(&invoke(&replay), &[r#""code":"proof.stale-evidence""#]);
            fs::write(&entry, source).unwrap();
            assert_rejected(&invoke(&replay), &[r#""code":"proof.stale-evidence""#]);
            fs::write(&receipt, &retained).unwrap();
        }
        fs::write(&entry, source).unwrap();
        succeed(invoke(&replay));
    }
}

#[test]
fn self_hosted_stale_evidence_preserves_proof_goals_and_spans() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    for (name, source, primary, goal, related) in [
        (
            "postcondition",
            r#"function keep(value: UInt64) -> UInt64
    requires value >= 2
    ensures result >= 1
{ value }
function main() -> UInt8 { 0 }
"#,
            "ensures result >= 1",
            "ensures result >= 1",
            None,
        ),
        (
            "assertion",
            r#"function keep(value: UInt64) -> UInt64
    requires value >= 2
    terminates
{
    proof { assert value >= 1 }
    value
}
function main() -> UInt8 { 0 }
"#,
            "assert value >= 1",
            "assert value >= 1",
            None,
        ),
        (
            "call",
            r#"function keep(value: UInt64) -> UInt64
    requires value >= 1
    requires value <= 999
{ value }
function caller(value: UInt64) -> UInt64
    requires value >= 2 and value <= 998
{ keep(value) }
function main() -> UInt8 { 0 }
"#,
            "keep(value)",
            "requires value >= 1\n    requires value <= 999",
            Some("requires value >= 1\n    requires value <= 999"),
        ),
        (
            "invariant",
            r#"function count(limit: UInt64) -> UInt64
    requires limit < 200
    terminates
{
    let mutable index: UInt64 = 0
    while index < limit
        invariant index <= limit
        decreases limit - index
    {
        index = index + 1
    }
    index
}
function main() -> UInt8 { 0 }
"#,
            "invariant index <= limit",
            "invariant index <= limit",
            Some("index < limit"),
        ),
    ] {
        let package = fixture.0.join(name);
        fs::create_dir(&package).unwrap();
        fs::write(
            package.join("package.truss"),
            format!(r#"package "{name}" {{}}"#),
        )
        .unwrap();
        fs::write(package.join("main.truss"), source).unwrap();
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(&compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(invoke(&["lock"]));
        let replay = ["check", "--replay-only", "--diagnostic-format=json"];
        assert_rejected(&invoke(&replay), &[r#""code":"proof.missing-evidence""#]);
        succeed(invoke(&["build"]));
        succeed(invoke(&replay));

        let receipt = package.join("build/aarch64-apple-darwin/.proof-cache");
        let retained = fs::read(&receipt).unwrap();
        assert_eq!(&retained[..8], b"TRAFP\x01\0\0");
        let mut empty = retained[..8].to_vec();
        empty.extend(0u32.to_le_bytes());
        fs::write(&receipt, &empty).unwrap();

        let assert_stale = || {
            let output = invoke(&replay);
            assert_rejected(&output, &[r#""code":"proof.stale-evidence""#]);
            let report = String::from_utf8(output.stderr).unwrap();
            let span = |location: &str| {
                let start = source.find(location).unwrap();
                let end = start + location.len();
                let line = source[..start]
                    .bytes()
                    .filter(|&byte| byte == b'\n')
                    .count()
                    + 1;
                let column = source[..start].rsplit('\n').next().unwrap().len() + 1;
                format!(
                    r#"{{"file":"main.truss","start":{start},"end":{end},"line":{line},"column":{column}}}"#
                )
            };
            assert!(
                report.contains(&format!(r#""primary":{}"#, span(primary))),
                "{name}: {report}"
            );
            let related = related.map_or_else(String::new, span);
            assert!(
                report.contains(&format!(r#""related":[{related}]"#)),
                "{name}: {report}"
            );
            let escaped = goal.replace('\n', "\\u000a");
            assert!(
                report.contains(&format!(r#""goal":"{escaped}""#)),
                "{name}: {report}"
            );
        };
        assert_stale();
        assert_eq!(fs::read(&receipt).unwrap(), empty);
        // Run the ordinary check with a decoded but unusable prior receipt.
        // Its fresh path must still establish the current obligations.
        succeed(invoke(&["check"]));

        if name == "postcondition" {
            // Keep the key of the one required certificate and replace the
            // derivation with a structurally valid single negated-goal step.
            assert_eq!(&retained[8..12], &1u32.to_le_bytes());
            let mut wrong_proof = retained[..44].to_vec();
            wrong_proof.extend(5u32.to_le_bytes());
            wrong_proof.extend([1, 0, 0, 0, 1]);
            fs::write(&receipt, &wrong_proof).unwrap();
            assert_stale();
            assert_eq!(fs::read(&receipt).unwrap(), wrong_proof);
        }

        fs::write(&receipt, &retained).unwrap();
        succeed(invoke(&replay));
    }
}

#[test]
fn self_hosted_replays_legacy_affine_traversal_without_search() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("legacy-affine-traversal");
    let build = package.join("build/aarch64-apple-darwin");
    fs::create_dir_all(&build).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "legacy-affine-traversal" {}"#,
    )
    .unwrap();
    let entry = package.join("main.truss");
    let source = include_str!("../fixtures/legacy-affine-traversal/main.truss");
    fs::write(&entry, source).unwrap();
    let receipt = build.join(".proof-cache");
    // Generated by the Truss compiler from 924d196 against this exact source.
    let archived = archived_proof(
        include_str!("../fixtures/legacy-affine-traversal/archived.proof"),
        "5bbb01658fd53e377b17bf53d8e1e6b5379ffa41d0151bad117755ba77fb954e",
    );
    fs::write(&receipt, &archived).unwrap();
    let invoke = |args: &[&str]| {
        bounded_output(
            Command::new(&compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let replay = ["check", "--replay-only", "--diagnostic-format=json"];
    succeed(invoke(&["lock"]));
    succeed(invoke(&replay));
    succeed(invoke(&["build", "--replay-only"]));
    let image = build.join("legacy-affine-traversal");
    succeed(bounded_output(&mut Command::new(&image)));
    assert_eq!(fs::read(&receipt).unwrap(), archived);

    // Preserve the key and replace its archived derivation with a valid
    // negated-goal step that cannot establish the required contradiction.
    let body = 48;
    let old_length = u32::from_le_bytes(archived[44..body].try_into().unwrap()) as usize;
    let mut wrong_proof = archived[..44].to_vec();
    wrong_proof.extend(5u32.to_le_bytes());
    wrong_proof.extend([1, 0, 0, 0, 1]);
    wrong_proof.extend_from_slice(&archived[body + old_length..]);
    fs::write(&receipt, &wrong_proof).unwrap();
    assert_rejected(&invoke(&replay), &[r#""code":"proof.stale-evidence""#]);
    assert_eq!(fs::read(&receipt).unwrap(), wrong_proof);

    fs::write(&receipt, &archived).unwrap();
    fs::write(
        &entry,
        source.replace("assert value > 1", "assert value > 2"),
    )
    .unwrap();
    assert_rejected(&invoke(&replay), &[r#""code":"proof.stale-evidence""#]);
    assert_eq!(fs::read(&receipt).unwrap(), archived);
    fs::write(&entry, source).unwrap();
    succeed(invoke(&replay));

    fs::remove_dir_all(package.join("build")).unwrap();
    succeed(invoke(&["build"]));
    let fresh = fs::read(&receipt).unwrap();
    let fresh_image = fs::read(&image).unwrap();
    assert_ne!(fresh, archived);
    succeed(invoke(&["build", "--replay-only"]));
    assert_eq!(fs::read(&receipt).unwrap(), fresh);
    assert_eq!(fs::read(&image).unwrap(), fresh_image);
}

fn json_source_span(source: &str, excerpt: &str) -> String {
    let start = source.find(excerpt).unwrap();
    let before = &source[..start];
    let line = before.bytes().filter(|&c| c == b'\n').count() + 1;
    let column = before.rsplit('\n').next().unwrap().len() + 1;
    format!(
        r#"{{"file":"main.truss","start":{start},"end":{},"line":{line},"column":{column}}}"#,
        start + excerpt.len()
    )
}

#[test]
fn both_compilers_locate_a_failed_guarded_postcondition_and_its_return() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let source = include_str!("../fixtures/threshold-scan/main.truss");
    let broken = source.replace("if readings[i] > limit", "if readings[i] >= limit");
    let clause = "(if result < readings.len { readings[result] > limit } else { true })";
    let return_site = "return i";
    for (stage, compiler) in [
        ("bootstrap", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("self-hosted", stage_one.as_path()),
    ] {
        let package = fixture.0.join(stage);
        fs::create_dir(&package).unwrap();
        fs::write(
            package.join("package.truss"),
            include_str!("../fixtures/threshold-scan/package.truss"),
        )
        .unwrap();
        let entry = package.join("main.truss");
        let run =
            |args: &[&str]| bounded_output(Command::new(compiler).current_dir(&package).args(args));
        fs::write(&entry, source).unwrap();
        succeed(run(&["lock"]));
        let replay = ["check", "--replay-only", "--diagnostic-format=json"];
        assert_rejected(&run(&replay), &[r#""code":"proof.missing-evidence""#]);
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/threshold-scan"),
        )));
        fs::write(&entry, &broken).unwrap();
        assert_rejected(&run(&replay), &[r#""code":"proof.stale-evidence""#]);
        fs::remove_dir_all(package.join("build")).unwrap();
        for action in ["check", "build"] {
            let json = run(&[action, "--diagnostic-format=json"]);
            assert!(!json.status.success());
            let report = String::from_utf8(json.stderr).unwrap();
            for expected in [
                r#""code":"proof.postcondition""#.to_owned(),
                format!(r#""primary":{}"#, json_source_span(&broken, clause)),
                format!(r#""related":[{}]"#, json_source_span(&broken, return_site)),
                format!(r#""goal":"{clause}""#),
            ] {
                assert!(
                    report.contains(&expected),
                    "{compiler:?} expected {expected}: {report}"
                );
            }
            let text = run(&[action]);
            assert!(!text.status.success());
            let report = String::from_utf8(text.stderr).unwrap();
            assert!(
                report.contains(clause) && report.contains(return_site),
                "{report}"
            );
        }

        let disjunction = "function impossible() -> UInt8 ensures result == 1 or result == 2 {\n    0\n}\nfunction main() -> UInt8 { 0 }\n";
        let propagated = "enum Trouble { Failed }\nfunction maybe(ok: Bool) -> Result<UInt8, Trouble> { if ok { Success(1) } else { Error(Failed) } }\nfunction checked(ok: Bool) -> Result<UInt8, Trouble>\n    ensures match result { Success(_) => true, Error(_) => false }\n{\n    let value = try maybe(ok)\n    Success(value)\n}\nfunction main() -> UInt8 { 0 }\n";
        for (source, goal, exit) in [
            (disjunction, "ensures result == 1 or result == 2", "}"),
            (
                propagated,
                "ensures match result { Success(_) => true, Error(_) => false }",
                "try maybe(ok)",
            ),
        ] {
            fs::write(&entry, source).unwrap();
            let output = run(&["check", "--diagnostic-format=json"]);
            assert!(!output.status.success());
            let report = String::from_utf8(output.stderr).unwrap();
            assert!(
                report.contains(&format!(r#""primary":{}"#, json_source_span(source, goal))),
                "{report}"
            );
            assert!(
                report.contains(&format!(
                    r#""related":[{}]"#,
                    json_source_span(source, exit)
                )),
                "{report}"
            );
        }
    }
}

#[test]
fn both_compilers_distinguish_multiplication_range_and_unsupported_arithmetic() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    for (stage, compiler) in [
        ("bootstrap", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("self-hosted", stage_one.as_path()),
    ] {
        let package = fixture.0.join(stage);
        fs::create_dir(&package).unwrap();
        fs::write(package.join("package.truss"), "package \"product\" {}\n").unwrap();
        let entry = package.join("main.truss");
        fs::write(&entry, "function main() -> UInt8 { 0 }").unwrap();
        let run =
            |args: &[&str]| bounded_output(Command::new(compiler).current_dir(&package).args(args));
        succeed(run(&["lock"]));
        for (input, output, expression, code, message) in [
            (
                "Int8",
                "Int16",
                "Int16(left) * Int16(right)",
                "proof.unsupported-arithmetic",
                "requires affine multiplication",
            ),
            (
                "UInt8",
                "UInt8",
                "left * right",
                "proof.unestablished",
                "cannot prove unsigned multiplication fits",
            ),
        ] {
            let source = format!(
                "function product(left: {input}, right: {input}) -> {output} terminates {{\n    {expression}\n}}\nfunction main() -> UInt8 {{ 0 }}\n"
            );
            fs::write(&entry, &source).unwrap();
            for action in ["check", "build"] {
                let json = run(&[action, "--diagnostic-format=json"]);
                assert!(!json.status.success());
                let report = String::from_utf8(json.stderr).unwrap();
                for expected in [
                    format!(r#""code":"{code}""#),
                    format!(r#""primary":{}"#, json_source_span(&source, expression)),
                    format!(r#""goal":"{expression}""#),
                    message.to_owned(),
                ] {
                    assert!(
                        report.contains(&expected),
                        "{compiler:?} expected {expected}: {report}"
                    );
                }
                let text = run(&[action]);
                assert!(!text.status.success());
                let report = String::from_utf8(text.stderr).unwrap();
                assert!(
                    report.contains(expression) && report.contains(message),
                    "{compiler:?}: {report}"
                );
            }
        }
    }
}
