// Copyright Bret Taylor

//! The single-import AArch64 Linux dynamic probe format.
//!
//! This development seam is separate from static package linking. The pinned
//! backend exports one ordinary function under the recorded name. The glibc
//! interpreter supplies load-time symbol resolution and applies GNU_RELRO.

use truss::digest::sha256;

const BASE: u64 = 0x40_0000;
const PAGE: usize = 0x1_0000;
const PROGRAM_HEADERS: usize = 7;
const PROGRAM_HEADER_BYTES: usize = 56;
const INTERPRETER: &[u8] = b"/lib/ld-linux-aarch64.so.1\0";
const INTERPRETER_OFFSET: usize = 64 + PROGRAM_HEADERS * PROGRAM_HEADER_BYTES;
const ENTRY: usize = 512;
const TEXT: usize = ENTRY + 16;
const STUB: [u32; 3] = [0x9000_0090, 0xf941_4210, 0xd61f_0200];
const STRINGS: &[u8] = b"\0truss_native_probe\0$ORIGIN/libtruss_probe.so\0";
const NEEDED_NAME: u64 = (b"\0truss_native_probe\0".len()) as u64;
const STRTAB: usize = PAGE + 0x100;
const SYMTAB: usize = PAGE + 0x200;
const HASH: usize = PAGE + 0x240;
const RELA: usize = PAGE + 0x260;
const GOT: usize = PAGE + 0x280;
const PIN: usize = PAGE + 0x2a0;
const BL: u32 = 0x9400_0000;
pub(crate) const DYNAMIC_PROBE_IMAGE_BYTES: usize = 2 * PAGE;

/// Entry and import site are byte offsets within the approved AArch64 text.
#[derive(Clone, Copy)]
pub(crate) struct ProbeObject<'a> {
    pub(crate) words: &'a [u32],
    pub(crate) entry: usize,
    pub(crate) import_site: usize,
}

fn text_end(object: ProbeObject<'_>) -> Result<usize, String> {
    // A bounded first-page text keeps the GOT thunk's ADRP displacement fixed.
    if object.words.is_empty() || object.words.len() > (4096 - TEXT - 12) / 4 {
        return Err("dynamic probe text must fit its first instruction page".into());
    }
    let length = object.words.len() * 4;
    if !object.entry.is_multiple_of(4)
        || object.entry >= length
        || !object.import_site.is_multiple_of(4)
        || object.import_site >= length
        || object.words[object.import_site / 4] != BL
    {
        return Err("invalid dynamic probe entry or import relocation".into());
    }
    Ok(TEXT + length)
}

fn accept_backend(backend: &[u8], pin: &[u8; 32]) -> Result<(), String> {
    if backend.len() < 64
        || &backend[..7] != b"\x7fELF\x02\x01\x01"
        || backend[16..20] != [3, 0, 183, 0]
    {
        return Err("dynamic probe backend must be little-endian ARM64 ET_DYN".into());
    }
    if sha256(backend).as_bytes() != pin {
        return Err("dynamic probe backend SHA-256 does not match the approved pin".into());
    }
    check_probe_backend(backend)
        .ok_or_else(|| "unsupported dynamic probe backend load or symbol layout".into())
}

const DYNAMIC_TAGS: [(u64, u64); 13] = [
    (1, NEEDED_NAME),           // DT_NEEDED.
    (4, BASE + HASH as u64),    // DT_HASH (SysV).
    (5, BASE + STRTAB as u64),  // DT_STRTAB.
    (6, BASE + SYMTAB as u64),  // DT_SYMTAB.
    (10, STRINGS.len() as u64), // DT_STRSZ.
    (11, 24),                   // DT_SYMENT.
    (7, BASE + RELA as u64),    // DT_RELA.
    (8, 24),                    // DT_RELASZ.
    (9, 24),                    // DT_RELAENT.
    (21, 0),                    // DT_DEBUG, initially empty.
    (30, 9),                    // DT_FLAGS: DF_ORIGIN | DF_BIND_NOW.
    (0x6fff_fffb, 129),         // DT_FLAGS_1: DF_1_ORIGIN | DF_1_NOW.
    (0, 0),                     // DT_NULL.
];

// p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align.
fn segments(text_size: usize) -> [[u64; 7]; PROGRAM_HEADERS] {
    let header_extent = (PROGRAM_HEADERS * PROGRAM_HEADER_BYTES) as u64;
    let interp = INTERPRETER_OFFSET as u64;
    let data = PAGE as u64;
    let dynamic = (DYNAMIC_TAGS.len() * 16) as u64;
    [
        [6, 4, 64, BASE + 64, header_extent, header_extent, 8],
        [
            3,
            4,
            interp,
            BASE + interp,
            INTERPRETER.len() as u64,
            INTERPRETER.len() as u64,
            1,
        ],
        [1, 5, 0, BASE, text_size as u64, text_size as u64, data],
        [1, 6, data, BASE + data, data, data, data],
        [2, 6, data, BASE + data, dynamic, dynamic, 8],
        [0x6474_e551, 6, 0, 0, 0, 0, 16],
        [0x6474_e552, 4, data, BASE + data, data, data, 1],
    ]
}

pub(crate) fn link_probe(
    object: ProbeObject<'_>,
    backend: &[u8],
    pin: &[u8; 32],
) -> Result<Vec<u8>, String> {
    let end = text_end(object)?;
    accept_backend(backend, pin)?;
    let mut image = vec![0; DYNAMIC_PROBE_IMAGE_BYTES];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    put(&mut image, 16, 2, 2);
    put(&mut image, 18, 2, 183);
    put(&mut image, 20, 4, 1);
    put(&mut image, 24, 8, BASE + ENTRY as u64);
    put(&mut image, 32, 8, 64);
    put(&mut image, 52, 2, 64);
    put(&mut image, 54, 2, PROGRAM_HEADER_BYTES as u64);
    put(&mut image, 56, 2, PROGRAM_HEADERS as u64);
    for (index, segment) in segments(end + 12).into_iter().enumerate() {
        let [kind, flags, offset, address, file, memory, alignment] = segment;
        let at = 64 + index * PROGRAM_HEADER_BYTES;
        put(&mut image, at, 4, kind);
        put(&mut image, at + 4, 4, flags);
        for (index, word) in [offset, address, address, file, memory, alignment]
            .into_iter()
            .enumerate()
        {
            put(&mut image, at + 8 + index * 8, 8, word);
        }
    }
    image[INTERPRETER_OFFSET..INTERPRETER_OFFSET + INTERPRETER.len()].copy_from_slice(INTERPRETER);
    let start = [
        BL | ((TEXT - ENTRY + object.entry) / 4) as u32,
        0xd280_0ba8,
        0xd400_0001,
        0xd420_0000,
    ];
    for (index, &word) in start.iter().chain(object.words).chain(&STUB).enumerate() {
        put(&mut image, ENTRY + 4 * index, 4, u64::from(word));
    }
    let call = TEXT + object.import_site;
    put(
        &mut image,
        call,
        4,
        u64::from(BL | ((end - call) / 4) as u32),
    );
    for (index, (tag, value)) in DYNAMIC_TAGS.into_iter().enumerate() {
        put(&mut image, PAGE + 16 * index, 8, tag);
        put(&mut image, PAGE + 16 * index + 8, 8, value);
    }
    image[STRTAB..STRTAB + STRINGS.len()].copy_from_slice(STRINGS);
    put(&mut image, SYMTAB + 24, 4, 1); // Imported symbol name offset.
    image[SYMTAB + 28] = 0x12; // STB_GLOBAL | STT_FUNC, undefined.
    put(&mut image, HASH, 4, 1); // One empty export bucket.
    put(&mut image, HASH + 4, 4, 2); // Two symbol table entries.
    put(&mut image, RELA, 8, BASE + GOT as u64);
    put(&mut image, RELA + 8, 8, (1 << 32) | 1025); // R_AARCH64_GLOB_DAT for symbol 1.
    image[PIN..PIN + 32].copy_from_slice(pin);
    Ok(image)
}

fn put(image: &mut [u8], start: usize, width: usize, value: u64) {
    image[start..start + width].copy_from_slice(&value.to_le_bytes()[..width]);
}

fn read(image: &[u8], start: usize, width: usize) -> u64 {
    let mut word = [0; 8];
    word[..width].copy_from_slice(&image[start..start + width]);
    u64::from_le_bytes(word)
}

fn region(image: &[u8], offset: u64, extent: u64) -> Option<&[u8]> {
    let start = usize::try_from(offset).ok()?;
    let end = usize::try_from(offset.checked_add(extent)?).ok()?;
    image.get(start..end)
}

fn backend_mapping<'a>(
    image: &'a [u8],
    headers: &[u8],
    address: u64,
    extent: u64,
    execute: bool,
) -> Option<&'a [u8]> {
    for header in headers.chunks_exact(PROGRAM_HEADER_BYTES) {
        if read(header, 0, 4) != 1 || (read(header, 4, 4) == 5) != execute {
            continue;
        }
        let start = read(header, 16, 8);
        let size = read(header, 32, 8);
        if let Some(relative) = address.checked_sub(start) {
            if relative.checked_add(extent)? <= size {
                return region(image, read(header, 8, 8).checked_add(relative)?, extent);
            }
        }
    }
    None
}

fn backend_name(strings: &[u8], offset: u64) -> Option<&[u8]> {
    let tail = strings.get(usize::try_from(offset).ok()?..)?;
    Some(&tail[..tail.iter().position(|&byte| byte == 0)?])
}

fn check_probe_backend(image: &[u8]) -> Option<()> {
    let count = read(image, 56, 2);
    if read(image, 24, 8) != 0 || read(image, 54, 2) != 56 || !(2..=16).contains(&count) {
        return None;
    }
    let headers = region(image, read(image, 32, 8), count * 56)?;
    let mut dynamic = None;
    let mut last_load_end = 0;
    for header in headers.chunks_exact(PROGRAM_HEADER_BYTES) {
        let kind = read(header, 0, 4);
        let flags = read(header, 4, 4);
        let offset = read(header, 8, 8);
        let address = read(header, 16, 8);
        let files = read(header, 32, 8);
        let memory = read(header, 40, 8);
        match kind {
            1 => {
                let align = read(header, 48, 8);
                if !matches!(flags, 4..=6)
                    || memory < files
                    || address < last_load_end
                    || !align.is_power_of_two()
                    || offset % align != address % align
                {
                    return None;
                }
                region(image, offset, files)?;
                last_load_end = address.checked_add(memory)?;
            }
            2 => {
                if dynamic.is_some() || flags != 6 || files != 7 * 16 || files != memory {
                    return None;
                }
                let rows = region(image, offset, files)?;
                if !std::ptr::eq(
                    rows,
                    backend_mapping(image, headers, address, files, false)?,
                ) {
                    return None;
                }
                dynamic = Some(rows);
            }
            6 | 0x6474_e552 => (),
            0x6474_e551 if flags == 6 => (),
            _ => return None,
        }
    }

    // The probe backend has one defined symbol and no dependencies, TLS,
    // initializers or dynamic relocations. Other DSOs use a future policy.
    let mut tags = [None; 15];
    let rows = dynamic?;
    for row in rows[..rows.len() - 16].chunks_exact(16) {
        let tag = read(row, 0, 8);
        if !matches!(tag, 4 | 5 | 6 | 10 | 11 | 14)
            || tags[tag as usize].replace(read(row, 8, 8)).is_some()
        {
            return None;
        }
    }
    if rows[rows.len() - 16..] != [0; 16] || tags[11]? != 24 || tags[10]? > 256 {
        return None;
    }
    let strings = backend_mapping(image, headers, tags[5]?, tags[10]?, false)?;
    if backend_name(strings, tags[14]?)? != b"libtruss_probe.so" {
        return None;
    }
    let symbols = backend_mapping(image, headers, tags[6]?, 48, false)?;
    let symbol = &symbols[24..];
    if symbols[..24] != [0; 24]
        || symbol[4..6] != [0x12, 0]
        || read(symbol, 6, 2) == 0
        || read(symbol, 16, 8) != 8
        || backend_name(strings, read(symbol, 0, 4))? != b"truss_native_probe"
    {
        return None;
    }
    let hash = backend_mapping(image, headers, tags[4]?, 8, false)?;
    let buckets = read(hash, 0, 4);
    if !(1..=32).contains(&buckets) || read(hash, 4, 4) != 2 {
        return None;
    }
    backend_mapping(image, headers, tags[4]?, (buckets + 4) * 4, false)?;
    let code = backend_mapping(image, headers, read(symbol, 8, 8), 8, true)?;
    if read(code, 0, 4) != 0x5280_0540 || read(code, 4, 4) != 0xd65f_03c0 {
        return None;
    }
    Some(())
}

/// Verify the emitted image against the independently supplied object and pin.
/// This checks the bytes before the dynamic loader mutates the GOT and DT_DEBUG.
pub(crate) fn verify_probe(
    image: &[u8],
    object: ProbeObject<'_>,
    backend: &[u8],
    pin: &[u8; 32],
) -> Result<(), String> {
    let end = text_end(object)?;
    accept_backend(backend, pin)?;
    if image.len() != DYNAMIC_PROBE_IMAGE_BYTES
        || &image[..16] != b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0"
        || read(image, 16, 2) != 2
        || read(image, 18, 2) != 183
        || read(image, 20, 4) != 1
        || read(image, 24, 8) != BASE + ENTRY as u64
        || read(image, 32, 8) != 64
        || read(image, 40, 8) != 0
        || read(image, 48, 4) != 0
        || read(image, 52, 2) != 64
        || read(image, 54, 2) != 56
        || read(image, 56, 2) != 7
        || image[58..64] != [0; 6]
    {
        return Err("invalid dynamic probe ELF header".into());
    }
    for (index, expected) in segments(end + 12).into_iter().enumerate() {
        let at = 64 + index * PROGRAM_HEADER_BYTES;
        let actual = [
            read(image, at, 4),
            read(image, at + 4, 4),
            read(image, at + 8, 8),
            read(image, at + 16, 8),
            read(image, at + 32, 8),
            read(image, at + 40, 8),
            read(image, at + 48, 8),
        ];
        if actual != expected || read(image, at + 24, 8) != actual[3] {
            return Err(format!("invalid dynamic probe program header {index}"));
        }
    }
    let interpreter_end = INTERPRETER_OFFSET + INTERPRETER.len();
    if &image[INTERPRETER_OFFSET..interpreter_end] != INTERPRETER {
        return Err("unexpected dynamic probe interpreter".into());
    }
    let entry = [
        BL | (4 + object.entry / 4) as u32,
        0xd280_0ba8,
        0xd400_0001,
        0xd420_0000,
    ];
    for (index, expected) in entry.into_iter().enumerate() {
        if read(image, ENTRY + index * 4, 4) != u64::from(expected) {
            return Err("unexpected dynamic probe entry instruction".into());
        }
    }
    for (index, &expected) in object.words.iter().enumerate() {
        let offset = index * 4;
        let word = read(image, TEXT + offset, 4) as u32;
        if offset == object.import_site {
            let destination = TEXT + offset + ((word & 0x03ff_ffff) as usize) * 4;
            if word >> 26 != 0b100101 || destination != end {
                return Err("invalid dynamic probe call relocation".into());
            }
        } else if word != expected {
            return Err("dynamic probe text differs from the approved object".into());
        }
    }
    for (index, expected) in STUB.into_iter().enumerate() {
        if read(image, end + index * 4, 4) != u64::from(expected) {
            return Err("unexpected dynamic probe GOT thunk".into());
        }
    }
    for (index, (tag, value)) in DYNAMIC_TAGS.into_iter().enumerate() {
        if read(image, PAGE + 16 * index, 8) != tag
            || read(image, PAGE + 16 * index + 8, 8) != value
        {
            return Err(format!("unexpected dynamic probe tag at slot {index}"));
        }
    }
    if &image[STRTAB..STRTAB + STRINGS.len()] != STRINGS {
        return Err("unexpected dynamic probe library or symbol name".into());
    }
    let mut expected_symbol = [0_u8; 48];
    expected_symbol[24] = 1;
    expected_symbol[28] = 0x12;
    if image[SYMTAB..SYMTAB + 48] != expected_symbol
        || [
            read(image, HASH, 4),
            read(image, HASH + 4, 4),
            read(image, HASH + 8, 4),
            read(image, HASH + 12, 4),
            read(image, HASH + 16, 4),
        ] != [1, 2, 0, 0, 0]
    {
        return Err("unexpected dynamic probe symbol or hash table".into());
    }
    if read(image, RELA, 8) != BASE + GOT as u64
        || read(image, RELA + 8, 8) != (1_u64 << 32) | 1025
        || read(image, RELA + 16, 8) != 0
        || read(image, GOT, 8) != 0
    {
        return Err("unexpected dynamic probe GOT relocation".into());
    }
    if &image[PIN..PIN + 32] != pin {
        return Err("unexpected dynamic probe embedded backend pin".into());
    }
    for unused in [
        interpreter_end..ENTRY,
        end + 12..PAGE,
        PAGE + DYNAMIC_TAGS.len() * 16..STRTAB,
        STRTAB + STRINGS.len()..SYMTAB,
        SYMTAB + 48..HASH,
        HASH + 20..RELA,
        RELA + 24..GOT,
        GOT + 8..PIN,
        PIN + 32..image.len(),
    ] {
        if image[unused].iter().any(|&byte| byte != 0) {
            return Err("nonzero reserved bytes in dynamic probe".into());
        }
    }
    Ok(())
}
