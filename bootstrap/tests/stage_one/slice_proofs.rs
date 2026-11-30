use super::*;

const SOURCE: &str = r#"
function first(bytes: &Slice<UInt8>) -> UInt8
    effects { read(bytes) }
    requires bytes.len > 0
    ensures result == bytes[0] and result == old(bytes[0])
    terminates
{
    bytes[0]
}

function byte_at(bytes: &Slice<UInt8>, index: UnsignedWord) -> UInt8
    effects { read(bytes) }
    ensures if index < bytes.len { result == bytes[index] } else { result == 0 }
    terminates
{
    if index >= bytes.len { return 0 }
    let end = index + 1
    first(&bytes[index..end])
}

function main() -> UInt8 {
    if byte_at(&"ABC", 1) == 'B' and byte_at(&"", 0) == 0 { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_prove_guarded_indexed_reads_across_immutable_subslices() {
    check_source_proof_parity(
        SOURCE,
        [
            SOURCE.replace("    bytes[0]\n", "    0\n"),
            SOURCE.replace("first(&bytes[index..end])", "first(&bytes[0..end])"),
            SOURCE.replace("result == old(bytes[0])", "result == old(bytes[bytes.len])"),
        ],
    );
}

#[test]
fn both_compilers_short_circuit_proof_indexing() {
    let source = r#"
function read_or_zero(bytes: &Slice<UInt8>, index: UnsignedWord) -> UInt8
    effects { read(bytes) }
    ensures index >= bytes.len or result == bytes[index]
    terminates
{
    proof {
        assert index >= bytes.len or bytes[index] == bytes[index]
        assert (index < bytes.len and bytes[index] != bytes[index]) == false
    }
    if index >= bytes.len { return 0 }
    bytes[index]
}

function main() -> UInt8 {
    if read_or_zero(&"", 0) == 0 and read_or_zero(&"B", 0) == 'B' { 0 } else { 1 }
}
"#;
    check_source_proof_parity(
        source,
        [
            source.replace("assert index >= bytes.len", "assert index > bytes.len"),
            source.replace("assert (index < bytes.len", "assert (index <= bytes.len"),
        ],
    );
}

#[test]
fn both_compilers_reject_overlapping_loans_in_indexed_contract_calls() {
    let source = r#"
function update(input: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> UInt8
    effects { read(input), write(output) }
    requires input.len > 0 and output.len > 0
    ensures result == old(input[0])
    terminates
{
    output[0] = 65
    input[0]
}
function main() -> UInt8 {
    let input = "B"
    let mutable output: [UInt8; 1] = [0]
    if update(&input, &mutable output) == 'B' and output[0] == 'A' { 0 } else { 1 }
}
"#;
    check_source_proof_parity(
        source,
        [
            source.replace(
                "update(&input, &mutable output)",
                "update(&output, &mutable output)",
            ),
            source.replace("result == old(input[0])", "output[0] == old(output[0])"),
        ],
    );
}
