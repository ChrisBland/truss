#[path = "../../src/elf_dynamic.rs"]
pub(crate) mod linker;

pub(crate) const PROBE: linker::ProbeObject<'static> = linker::ProbeObject {
    words: &[0xa9bf_7bfd, 0x9400_0000, 0xa8c1_7bfd, 0xd65f_03c0],
    entry: 0,
    import_site: 4,
};
pub(crate) const BACKEND_DYNAMIC_OFFSET: usize = 0x240;

// Independent ELF fixture for the archived backend shape. The separately
// assembled backend.s is used for the native reference run.
pub(crate) fn backend() -> Vec<u8> {
    let mut bytes = vec![0_u8; 0x1_0008];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    put(&mut bytes, 16, 2, 3);
    put(&mut bytes, 18, 2, 183);
    put(&mut bytes, 20, 4, 1);
    put(&mut bytes, 32, 8, 64);
    put(&mut bytes, 52, 2, 64);
    put(&mut bytes, 54, 2, 56);
    put(&mut bytes, 56, 2, 4);
    for (row, [kind, flags, offset, extent, align]) in [
        [1, 6, 0, 0x2b0, 0x1_0000],
        [1, 5, 0x1_0000, 8, 0x1_0000],
        [2, 6, BACKEND_DYNAMIC_OFFSET as u64, 112, 8],
        [0x6474_e551, 6, 0, 0, 16],
    ]
    .into_iter()
    .enumerate()
    {
        let start = 64 + row * 56;
        put(&mut bytes, start, 4, kind);
        put(&mut bytes, start + 4, 4, flags);
        for (index, value) in [offset, offset, offset, extent, extent, align]
            .into_iter()
            .enumerate()
        {
            put(&mut bytes, start + 8 + index * 8, 8, value);
        }
    }
    let strings = b"\0truss_native_probe\0libtruss_probe.so\0";
    bytes[0x180..0x180 + strings.len()].copy_from_slice(strings);
    put(&mut bytes, 0x1b0 + 24, 4, 1);
    bytes[0x1b0 + 28] = 0x12;
    put(&mut bytes, 0x1b0 + 30, 2, 1);
    put(&mut bytes, 0x1b0 + 32, 8, 0x1_0000);
    put(&mut bytes, 0x1b0 + 40, 8, 8);
    for (index, value) in [2, 2, 0, 1, 0, 0].into_iter().enumerate() {
        put(&mut bytes, 0x1f0 + index * 4, 4, value);
    }
    for (index, (tag, value)) in [
        (14, 20),
        (6, 0x1b0),
        (11, 24),
        (5, 0x180),
        (10, strings.len() as u64),
        (4, 0x1f0),
        (0, 0),
    ]
    .into_iter()
    .enumerate()
    {
        put(&mut bytes, BACKEND_DYNAMIC_OFFSET + index * 16, 8, tag);
        put(
            &mut bytes,
            BACKEND_DYNAMIC_OFFSET + index * 16 + 8,
            8,
            value,
        );
    }
    put(&mut bytes, 0x1_0000, 4, 0x5280_0540);
    put(&mut bytes, 0x1_0004, 4, 0xd65f_03c0);
    bytes
}

fn put(bytes: &mut [u8], offset: usize, width: usize, word: u64) {
    bytes[offset..offset + width].copy_from_slice(&word.to_le_bytes()[..width]);
}
