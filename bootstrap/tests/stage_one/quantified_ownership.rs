use super::*;

#[test]
fn both_compilers_distinguish_quantified_indices_from_moved_owners() {
    let source = r#"
function relay(input: Storage<UInt64>) -> Storage<UInt64>
    requires input.len == 0
    ensures result.len == 0
    terminates
{
    input
}

function examine(input: Storage<UInt64>) -> UInt8 effects { host_io }
    requires input.len == 0
{
    let returned = relay(input)
    proof { assert forall(i, returned.len, returned[i] == 0) }
    release_storage(returned)
    0
}

function main() -> UInt8 effects { host_io } {
    match allocate<UInt64>(0) {
        Success(owner) => examine(owner),
        Error(_) => 1,
    }
}
"#;
    let moved = source.replace(
        "forall(i, returned.len, returned[i]",
        "forall(i, input.len, input[i]",
    );
    check_source_proof_parity(source, [moved]);
}
