use super::*;

#[test]
fn both_compilers_return_early_with_enclosing_operands_on_the_stack() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("early-return");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"early-return\" {}").unwrap();
    fs::write(
        package.join("main.truss"),
        r#"
function early(stop: Bool) -> UInt8
    ensures if stop { result == 19 } else { result == 42 }
    terminates
{
    11 + (if stop { return 19 } else { 31 })
}
function main() -> UInt8 { if early(true) == 19 and early(false) == 42 { 0 } else { 1 } }
"#,
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for (name, tool) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        let image = fixture.0.join(name);
        succeed(bounded_output(
            Command::new(tool)
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image),
        ));
        succeed(bounded_output(&mut Command::new(image)));
    }
}

#[test]
fn typed_core_rejects_invalid_stack_control_flow_and_call_shapes() {
    let fixture = Fixture::new();
    let compiler = fixture.0.join("compiler");
    compiler_package::copy_to(&compiler);
    let main = compiler.join("main.truss");
    let original = fs::read_to_string(&main).unwrap();
    let original = original.replacen("function main()", "function compiler_entry()", 1);
    fs::write(
        &main,
        original
            + r#"
function check_records(words: &Slice<UnsignedWord>, callee_at: UnsignedWord) -> Bool effects { host_io, read(words) } {
    let plan: [UnsignedWord; PARSER_PLAN_WORDS] = [2; PARSER_PLAN_WORDS]
    let mutable header: [UnsignedWord; PARSER_FUNCTION_BASE] = [0; PARSER_FUNCTION_BASE]
    let size = parser_layout_workspace(&plan, 0, 0, &mutable header)
    let mutable state = match workspace_words(size) {
        Success(owner) => owner,
        Error(_) => { return false },
    }
    defer release_storage(state)
    parser_layout_workspace(&plan, 0, 0, &mutable state);
    state[2] = words.len
    state[3] = 1
    state[11] = 1
    state[function_record(0) + 2] = 8
    state[proof_function_row(&state, 0) + 7] = words.len
    if callee_at != 0 {
        let signature = function_record(1)
        let obligation_row = proof_function_row(&state, 1)
        state[3] = 2
        state[proof_function_row(&state, 0) + 7] = callee_at
        state[signature + 1] = 1
        state[signature + 2] = 8
        state[signature + 8] = 8
        state[obligation_row + 4] = callee_at
        state[obligation_row + 7] = words.len
    }
    check_typed_core(words, &mutable state)
}

function main() -> UInt8 effects { host_io } {
    let valid: [UnsignedWord; 12] = [1, 0, 0, 0, 3, 5, 0, 0, 2, 1, 0, 0]
    if check_records(&valid, 0) == false { return 1 }
    let underflow: [UnsignedWord; 16] = [1, 0, 0, 0, 6, 0, 0, 0, 3, 5, 0, 0, 2, 1, 0, 0]
    if check_records(&underflow, 0) { return 2 }
    let inconsistent: [UnsignedWord; 24] = [
        1, 0, 0, 0, 3, 0, 0, 0, 9, 0, 0, 0,
        3, 4, 0, 0, 7, 0, 0, 0, 2, 1, 0, 0,
    ]
    if check_records(&inconsistent, 0) { return 3 }
    let entry_call: [UnsignedWord; 12] = [1, 0, 0, 0, 10, 1, 0, 1, 2, 1, 0, 0]
    if check_records(&entry_call, 0) { return 4 }

    let mutable call: [UnsignedWord; 28] = [
        1, 0, 0, 0, 3, 5, 0, 0, 10, 2, 1, 1, 2, 1, 0, 0,
        1, 2, 1, 1, 4, 0, 0, 0, 2, 1, 0, 0,
    ]
    if check_records(&call, 16) == false { return 5 }
    call[10] = 0
    if check_records(&call, 16) { return 6 }
    call[10] = 1
    call[11] = 2
    if check_records(&call, 16) { return 7 }
    0
}
"#,
    )
    .unwrap();
    let executable = fixture.0.join("core-validator");
    fixture.bootstrap(&compiler, &executable);
    succeed(bounded_output(&mut Command::new(executable)));
}
