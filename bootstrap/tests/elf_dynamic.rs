#[path = "support/dynamic_probe.rs"]
mod dynamic_probe;

use dynamic_probe::{
    BACKEND_DYNAMIC_OFFSET, PROBE, backend,
    linker::{link_probe, verify_probe},
};
use truss::digest::sha256;

#[test]
fn linux_dynamic_probe_checks_layout_relocations_and_backend_pin() {
    let backend = backend();
    let digest = sha256(&backend);
    let pin = digest.as_bytes();
    let image = link_probe(PROBE, &backend, pin).unwrap();
    verify_probe(&image, PROBE, &backend, pin).unwrap();

    for (offset, diagnostic) in [
        (64 + 3 * 56 + 4, "program header"),
        (456, "interpreter"),
        (532, "call relocation"),
        (544, "GOT thunk"),
        (0x1_0000, "dynamic probe tag"),
        (0x1_0101, "library or symbol name"),
        (0x1_0268, "GOT relocation"),
        (0x1_0280, "GOT relocation"),
        (0x1_02a0, "embedded backend pin"),
        (0x1_ffff, "reserved bytes"),
    ] {
        let mut candidate = image.clone();
        candidate[offset] ^= 1;
        let error = verify_probe(&candidate, PROBE, &backend, pin).unwrap_err();
        assert!(error.contains(diagnostic), "offset {offset:#x}: {error}");
    }
    let mut changed = backend.clone();
    changed[BACKEND_DYNAMIC_OFFSET] = 1; // Insert DT_NEEDED in the backend.
    assert!(
        verify_probe(&image, PROBE, &changed, pin)
            .unwrap_err()
            .contains("SHA-256")
    );
    let changed_pin = sha256(&changed);
    assert!(
        link_probe(PROBE, &changed, changed_pin.as_bytes())
            .unwrap_err()
            .contains("backend load or symbol layout")
    );

    let mut invalid_object = PROBE;
    invalid_object.import_site = 2;
    assert!(
        link_probe(invalid_object, &backend, pin)
            .unwrap_err()
            .contains("import relocation")
    );
}
