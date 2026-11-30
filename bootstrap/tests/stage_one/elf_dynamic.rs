use super::*;

#[path = "../support/dynamic_probe.rs"]
mod dynamic_probe;

#[test]
fn self_hosted_dynamic_probe_matches_bootstrap_and_rejects_malformed_inputs() {
    use dynamic_probe::{
        PROBE, backend,
        linker::{link_probe, verify_probe},
    };
    use truss::digest::sha256;

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let backend = backend();
    let digest = sha256(&backend);
    let pin = digest.as_bytes();
    let bytes = pin.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
    let mut source = include_bytes!("../../../compiler/elf.truss").to_vec();
    source.extend_from_slice(include_bytes!("../../../compiler/elf_dynamic.truss"));
    source.extend_from_slice(
        r#"

function main() -> UInt8 effects { write_stdout } {
    let code: [UnsignedWord; 4] = [2847898621, 2483027968, 2831252477, 3596551104]
    let malformed: [UnsignedWord; 2] = [2483027968, 4294967296]
    let pin: [UInt8; 32] = [PIN_BYTES]
    let mutable image: [UInt8; ELF_DYNAMIC_PROBE_BYTES] = [17; ELF_DYNAMIC_PROBE_BYTES]
    if elf_write_dynamic_probe(&code, 0, 2, &pin, &mutable image) != 0 or image[0] != 17 { return 1 }
    if elf_write_dynamic_probe(&code, 0, 4, &pin[0..31], &mutable image) != 0 or image[0] != 17 { return 2 }
    if elf_write_dynamic_probe(&malformed, 0, 0, &pin, &mutable image) != 0 or image[0] != 17 { return 3 }
    if elf_write_dynamic_probe(&code, 0, 4, &pin, &mutable image) != image.len { return 4 }
    let mutable at: UnsignedWord = 0
    while at < image.len {
        write_byte(image[at]);
        at = at + 1
    }
    0
}
"#.replace("PIN_BYTES", &bytes).as_bytes(),
    );
    let writer = fixture.save_executable(
        &succeed(fixture.compile(&compiler, &source)),
        "dynamic-writer",
    );
    let image = succeed(bounded_output(&mut Command::new(writer)));
    verify_probe(&image, PROBE, &backend, pin).unwrap();
    assert_eq!(image, link_probe(PROBE, &backend, pin).unwrap());
}
