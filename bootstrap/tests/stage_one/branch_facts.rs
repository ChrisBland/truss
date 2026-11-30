use super::*;

const SOURCE: &str = include_str!("../../../compiler/proof_branch_facts.truss");

const EXERCISE: &str = r#"
const EXERCISE_FLOW_WORDS: UnsignedWord = PROOF_LOCAL_BASE + 4

function late_observation(flow: &mutable Slice<UnsignedWord>, first: UnsignedWord, second: UnsignedWord)
    -> () effects { read(flow), write(flow) }
    requires first < flow.len and second < flow.len
    requires first != 0 and second != 0
    ensures flow[0] == old(flow[0])
    terminates
{
    flow[first] = 71
    flow[second] = 91
}

function main() -> UInt8 {
    let mutable flow: [UnsignedWord; EXERCISE_FLOW_WORDS] = [91; EXERCISE_FLOW_WORDS]
    flow[0] = 17
    flow[3] = 0
    flow[18] = 2
    flow[22] = PROOF_LOCAL_BASE
    let taken = proof_taken_branch(7, 32, false, true)
    let following = proof_fallthrough_branch(8, 24, false, true)
    if taken.cursor != 32 or taken.truth or taken.loop_test == false or taken.taken == false
        or following.cursor != 24 or following.truth == false or following.taken { return 1 }
    if proof_fact(&mutable flow, taken.predicate, taken.truth) == false
        or proof_fact(&mutable flow, following.predicate, following.truth) == false { return 2 }
    if flow[0] != 17 or flow[3] != 2
        or flow[PROOF_LOCAL_BASE] != 14 or flow[PROOF_LOCAL_BASE + 1] != 17 { return 3 }
    if proof_enter_branch(&mutable flow, taken.cursor) == false
        or flow[0] != 32 or flow[3] != 2
        or flow[PROOF_LOCAL_BASE] != 14 or flow[PROOF_LOCAL_BASE + 1] != 17 { return 9 }
    flow[0] = 17
    if proof_fact(&mutable flow, 1, true) or flow[3] != 2 { return 4 }

    flow[3] = 1
    flow[22] = flow.len - 1
    if proof_fact(&mutable flow, 1, true) { return 5 }
    flow[22] = 0
    if proof_fact(&mutable flow, 1, true) or flow[0] != 17 { return 6 }
    flow[22] = PROOF_LOCAL_BASE
    if proof_fact(&mutable flow, 0, false)
        or proof_fact(&mutable flow, 9223372036854775808, false)
        or flow[3] != 1 or flow[PROOF_LOCAL_BASE + 1] != 17 or flow[flow.len - 1] != 91 { return 7 }
    let mutable short: [UnsignedWord; 3] = [55, 66, 77]
    if proof_fact(&mutable short, 1, true) or short[0] != 55 { return 8 }
    0
}
"#;

#[test]
fn both_compilers_check_the_branch_fact_transition_used_in_proof_replay() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("branch-facts");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "branch-facts" {}"#,
    )
    .unwrap();
    fs::write(package.join("main.truss"), EXERCISE).unwrap();
    let proof_source = package.join("proof_branch_facts.truss");
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(Command::new(compiler).current_dir(&package).args(args))
    };
    for compiler in [c0, c1.as_path()] {
        fs::write(&proof_source, SOURCE).unwrap();
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/branch-facts"),
        )));
        for (original, mutation) in [
            ("truth: jump_on_true == false", "truth: jump_on_true"),
            (
                "predicate * 2 + (if truth { 1 } else { 0 })",
                "predicate * 2",
            ),
            ("flow[3] = count + 1", "flow[3] = count"),
            ("flow[base + count] =", "flow[0] ="),
            ("flow[0] = cursor", "flow[1] = cursor"),
        ] {
            assert_eq!(SOURCE.matches(original).count(), 1);
            fs::write(&proof_source, SOURCE.replace(original, mutation)).unwrap();
            assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
        }
        fs::write(&proof_source, SOURCE).unwrap();
        let entry = package.join("main.truss");
        fs::write(
            &entry,
            EXERCISE.replace("first != 0 and second != 0", "first != 0"),
        )
        .unwrap();
        assert_rejected(&run(compiler, &["check"]), &["source verification failed"]);
        fs::write(entry, EXERCISE).unwrap();
    }
}
