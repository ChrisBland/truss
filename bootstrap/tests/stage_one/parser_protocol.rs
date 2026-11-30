use super::*;
use std::collections::{BTreeMap, BTreeSet};

fn declarations(source: &str) -> BTreeMap<&str, usize> {
    source
        .lines()
        .filter_map(|line| {
            let line = line.strip_prefix("const ")?;
            let (name, rest) = line.split_once(": UnsignedWord = ")?;
            Some((name, rest.parse().unwrap()))
        })
        .collect()
}

#[test]
fn parser_header_and_frame_schemas_keep_distinct_address_domains() {
    let header = declarations(include_str!("../../../compiler/parser_state.truss"));
    let workspace = declarations(include_str!("../../../compiler/parser_workspace.truss"));
    let limit = workspace["PARSER_FUNCTION_BASE"];
    let mut used = BTreeMap::new();
    for (&name, &offset) in &header {
        assert!(offset < limit, "{name} overlaps the function table");
        assert_eq!(used.insert(offset, name), None, "header word {offset}");
    }
    assert_eq!(used.len(), header.len());

    let frames = include_str!("../../../compiler/parser_frames.truss");
    let fields = declarations(frames);
    let payload = frames.split_once("// Payload offsets").unwrap().1;
    for (name, offset) in declarations(payload) {
        if !name.starts_with("PM_LOAN_") {
            assert!(
                (fields["PM_DATA"]..fields["PM_FRAME_WORDS"]).contains(&offset),
                "{name} does not fit a continuation frame"
            );
        }
    }
    let actions = declarations(include_str!("../../../compiler/parser_actions.truss"));
    let mut tags = BTreeSet::new();
    for (name, tag) in actions {
        assert!(tags.insert(tag), "duplicate action tag {tag}: {name}");
    }
}

#[test]
fn both_compilers_preserve_parser_frames_checkpoints_and_action_membership() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("parser-protocol");
    compiler_package::copy_to(&package);
    let main = package.join("main.truss");
    let mut source = fs::read_to_string(&main).unwrap().replacen(
        "function main()",
        "function compiler_entry()",
        1,
    );
    let actions = declarations(include_str!("../../../compiler/parser_actions.truss"));
    let names = actions.keys().copied().collect::<Vec<_>>().join(", ");
    source.push_str(&format!(
        "\nfunction protocol_actions() -> Bool {{\nlet actions: [UnsignedWord; {}] = [{}]\nlet mutable tag: UnsignedWord = 0\nwhile tag < 512 {{\nlet mutable found = false\nlet mutable index: UnsignedWord = 0\nwhile index < actions.len {{ if actions[index] == tag {{ found = true }}; index = index + 1 }}\nlet group = pm_action_group(tag)\nif found and group == 0 or found == false and group != 0 {{ return false }}\ntag = tag + 1\n}}\ntrue\n}}\n",
        actions.len(), names
    ));
    source.push_str(
        r#"
function main() -> UInt8 effects { host_io } {
    if protocol_actions() == false { return 1 }
    if PM_CALL_LOANS + CALL_LOAN_CAPACITY > PM_FRAME_WORDS { return 2 }
    let mutable plan: [UnsignedWord; PARSER_PLAN_WORDS] = [8; PARSER_PLAN_WORDS]
    plan[9] = 2048
    let mutable header: [UnsignedWord; PARSER_FUNCTION_BASE] = [0; PARSER_FUNCTION_BASE]
    let size = parser_layout_workspace(&plan, 0, 0, &mutable header)
    let mutable state = match workspace_words(size) {
        Success(owner) => owner,
        Error(_) => { return 3 },
    }
    defer release_storage(state)
    parser_layout_workspace(&plan, 0, 0, &mutable state);
    let checkpoint = state[PARSER_SCRATCH_USED]
    if pm_push(&mutable state, 6, PM_FRAME_WORDS) != 0
        or pm_push(&mutable state, PM_CALL, PM_FRAME_WORDS - 1) != 0
        or state[PARSER_SCRATCH_USED] != checkpoint { return 4 }
    let parent = pm_push(&mutable state, PM_CALL, PM_FRAME_WORDS)
    if parent == 0 or state[parent + PM_FRAME_PREVIOUS] != 0
        or state[parent + PM_FRAME_WORD_COUNT] != PM_FRAME_WORDS { return 5 }
    let loan = parent + PM_CALL_LOANS
    state[loan + PM_LOAN_LOCAL_ID] = 7
    state[loan + PM_LOAN_PREVIOUS_CAPTURE] = 99
    let extra = parser_allocate_scratch(&mutable state, 7)
    if extra == 0 { return 6 }
    state[extra] = 1234
    let retained = state[PARSER_SCRATCH_USED]
    if pm_child(&mutable state, PM_PRIMARY, PM_CALL_ARGUMENT_DONE) == 0 { return 7 }
    let child = pm_frame(&state)
    if child == parent or state[child + PM_FRAME_PREVIOUS] != parent
        or state[parent + PM_ACTION] != PM_CALL_ARGUMENT_DONE { return 8 }
    if pm_finish(&mutable state, 8) == 0 or pm_frame(&state) != parent
        or pm_result(&state) != 8 or state[PARSER_SCRATCH_USED] != retained
        or state[extra] != 1234 or state[loan + PM_LOAN_LOCAL_ID] != 7
        or state[loan + PM_LOAN_PREVIOUS_CAPTURE] != 99 { return 9 }
    if pm_tail(&mutable state, 6) != 0
        or state[parent + PM_ACTION] != PM_CALL_ARGUMENT_DONE { return 10 }
    if pm_tail(&mutable state, PM_CALL_ARGUMENT) == 0
        or state[loan + PM_LOAN_LOCAL_ID] != 7 { return 11 }

    let input: [UInt8; 2] = ['(', ')']
    let tokens: [UnsignedWord; 9] = [40, 0, 1, 41, 1, 2, 0, 2, 2]
    let mutable words: [UnsignedWord; 32] = [0; 32]
    state[PARSER_CURSOR] = 0
    state[PARSER_TOKEN_COUNT] = 3
    state[PM_ENTRY] = PM_PRIMARY
    if pm_run(&input, &tokens, &mutable words, &mutable state) != 1
        or pm_frame(&state) != parent or state[PARSER_SCRATCH_USED] != retained
        or state[loan + PM_LOAN_PREVIOUS_CAPTURE] != 99 { return 12 }

    let malformed: [UInt8; 1] = ['(']
    let incomplete: [UnsignedWord; 6] = [40, 0, 1, 0, 1, 1]
    state[PARSER_CURSOR] = 0
    state[PARSER_TOKEN_COUNT] = 2
    state[PM_ENTRY] = PM_PRIMARY
    if pm_run(&malformed, &incomplete, &mutable words, &mutable state) != 0
        or pm_frame(&state) != parent or state[PARSER_SCRATCH_USED] != retained
        or state[extra] != 1234 { return 13 }
    if pm_finish(&mutable state, 42) == 0 or pm_frame(&state) != 0
        or pm_result(&state) != 42 or state[PARSER_SCRATCH_USED] != checkpoint { return 14 }
    0
}
"#,
    );
    fs::write(main, source).unwrap();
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
