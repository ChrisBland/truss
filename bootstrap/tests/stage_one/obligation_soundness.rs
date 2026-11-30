use super::*;

const SOURCE: &str = r#"
record Counter { remaining: UInt8 }

function take(counter: &mutable Counter, consumed: UInt8) -> Bool
    effects { read(counter), write(counter) }
    requires to_natural(counter.remaining) + to_natural(consumed) <= 16
    ensures if old(counter.remaining) == 0 {
        result == false and counter.remaining == 0
    } else {
        result and to_natural(counter.remaining) + 1 == to_natural(old(counter.remaining))
    }
    terminates
{
    if counter.remaining == 0 { return false }
    counter.remaining = counter.remaining - 1
    true
}

function drain(limit: UInt8) -> UInt8
    requires limit <= 16
    ensures result == limit
    terminates
{
    let mutable counter = Counter { remaining: limit }
    let mutable consumed: UInt8 = 0
    while take(&mutable counter, consumed)
        invariant to_natural(consumed) + to_natural(counter.remaining) == to_natural(limit)
        decreases counter.remaining
    {
        proof { assert to_natural(consumed) + to_natural(counter.remaining) + 1 == to_natural(limit) }
        consumed = consumed + 1
    }
    proof { assert counter.remaining == 0 }
    consumed
}

function main() -> UInt8 {
    let mutable limit: UInt8 = 0
    while limit <= 16 {
        if drain(limit) != limit { return 1 }
        limit = limit + 1
    }
    0
}
"#;

#[test]
fn both_compilers_check_mutating_loop_conditions_and_replay_current_obligations() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("guard-obligations");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"guard-obligations\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let mutations = [
        // This precondition holds for the first condition evaluation only.
        (
            "to_natural(consumed) <= 16",
            "to_natural(consumed) <= 16 and consumed == 0",
            "precondition of take is not established",
        ),
        // The guard has already changed the counter before the body begins.
        (
            " + 1 == to_natural(limit) }",
            " == to_natural(limit) }",
            "proof assertion is not established",
        ),
        // With one byte of budget left, the entry and exit states disagree.
        (
            "ensures if old(counter.remaining) == 0",
            "ensures if counter.remaining == 0",
            "postcondition is not established",
        ),
        (
            "decreases counter.remaining",
            "decreases 0",
            "loop decreases measure does not strictly decrease",
        ),
        (
            "consumed = consumed + 1",
            "consumed = consumed",
            "loop invariant is not preserved",
        ),
    ];
    for compiler in [c0, c1.as_path()] {
        fs::write(&entry, SOURCE).unwrap();
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/guard-obligations"),
        )));

        for (before, after, c0_diagnostic) in mutations {
            assert_eq!(SOURCE.matches(before).count(), 1, "{before}");
            fs::write(&entry, SOURCE.replace(before, after)).unwrap();
            let derived = run(compiler, &["check"]);
            let expected = if compiler == c0 {
                c0_diagnostic
            } else {
                "source verification failed"
            };
            assert_rejected(&derived, &[expected]);
            let replayed = run(compiler, &["check", "--replay-only"]);
            assert_rejected(
                &replayed,
                &[
                    "source verification",
                    "no replayable certificate for affine obligation",
                ],
            );
        }
    }
}

const RESULT_FORWARDING: &str = r#"
function select(vector: Storage<UInt16>, bytes: &Slice<UInt8>, keep: Bool)
    -> Result<Storage<UInt16>, Storage<UInt16>>
    effects { read(bytes) }
    ensures match result {
        Success(kept) => STORAGE_GUARANTEE,
        Error(_) => true,
    }
    terminates
{
    if keep { Success(vector) } else { Error(vector) }
}

function forward(vector: Storage<UInt16>, bytes: &Slice<UInt8>, keep: Bool)
    -> Result<Storage<UInt16>, Storage<UInt16>>
    effects { read(bytes) }
    ensures match result {
        Success(kept) => STORAGE_GUARANTEE,
        Error(_) => true,
    }
    terminates
{
    select(vector, bytes, keep)
}

function exercise(bytes: &Slice<UInt8>, keep: Bool) -> Bool effects { host_io, read(bytes) } {
    let mutable vector = match allocate<UInt16>(1) {
        Success(value) => value,
        Error(_) => { return false },
    }
    let initialized = initialize_next(vector, 431)
    proof { assert initialized }
    let mutable result = match forward(vector, bytes, keep) {
        Success(kept) => kept,
        Error(returned) => returned,
    }
    let marker = match pop_initialized(result) { Some(value) => value, None => 0 }
    release_storage(result)
    marker == 431
}

function main() -> UInt8 effects { host_io } {
    if exercise(&"", true) and exercise(&"x", true) and exercise(&"other", false) { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_preserve_storage_guarantees_across_call_results() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("result-obligations");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"result-obligations\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let cases = [
        // Forwarding an intact Result must retain the typed payload's content identity.
        "same_elements(kept, old(vector))",
        // The nested test reads bytes only under the surrounding length guard.
        "if bytes.len > 0 { if bytes[0] == 'x' { same_elements(kept, old(vector)) } else { true } } else { true }",
    ];
    for guarantee in cases {
        let source = RESULT_FORWARDING.replace("STORAGE_GUARANTEE", guarantee);
        fs::write(&entry, source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        for compiler in [c0, c1.as_path()] {
            for args in [&["build"][..], &["check", "--replay-only"]] {
                succeed(bounded_output(
                    Command::new(compiler)
                        .env("PATH", "/nonexistent")
                        .current_dir(&package)
                        .args(args),
                ));
            }
            succeed(bounded_output(&mut Command::new(
                package.join("build/aarch64-apple-darwin/result-obligations"),
            )));
        }
    }
}
