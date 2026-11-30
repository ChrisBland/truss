// Copyright Bret Taylor

//! Write the Darwin arm64 relocatable object used by the bootstrap.

use std::collections::{BTreeMap, BTreeSet};

use crate::asm::ObjectCode;

const HEADER_SIZE: usize = 32;
const SEGMENT_64_SIZE: usize = 72;
const SECTION_64_SIZE: usize = 80;
const BUILD_VERSION_SIZE: usize = 24;
const SYMTAB_SIZE: usize = 24;
const DYSYMTAB_SIZE: usize = 80;
const NLIST_64_SIZE: usize = 16;
const RELOCATION_SIZE: usize = 8;
const INSTRUCTION_SIZE: usize = 4;

const MH_MAGIC_64: u32 = 0xfeed_facf;
const CPU_TYPE_ARM64: u32 = 0x0100_000c;
const MH_OBJECT: u32 = 1;
const LC_SEGMENT_64: u32 = 0x19;
const LC_BUILD_VERSION: u32 = 0x32;
const LC_SYMTAB: u32 = 2;
const LC_DYSYMTAB: u32 = 0xb;
const TEXT_ATTRIBUTES: u32 = 0x8000_0400;
const PLATFORM_MACOS: u32 = 1;
const ARM64_MINIMUM_MACOS: u32 = 11 << 16;
const N_EXT: u8 = 1;
const N_SECT: u8 = 0x0e;

const BL_ZERO: [u8; INSTRUCTION_SIZE] = 0x9400_0000_u32.to_le_bytes();
const BRANCH26_EXTERNAL: u32 = 1 << 24 | 2 << 25 | 1 << 27 | 2 << 28;

type Check<T> = Result<T, String>;

pub fn write(code: &ObjectCode, evidence: &[u8]) -> Check<Vec<u8>> {
    if code.text.is_empty()
        || !code.text.len().is_multiple_of(INSTRUCTION_SIZE)
        || !instruction_address(code.entry_offset, &code.text)
    {
        return Err("object entry is outside aligned ARM64 text".into());
    }

    // An object has one external definition followed by its undefined symbols.
    // The generated code already resolves calls and branches within __text.
    let mut names = BTreeSet::new();
    let mut calls = BTreeMap::new();
    for call in &code.external_calls {
        let start = call.offset as usize;
        if !matches!(call.symbol.as_str(), "_getchar" | "_putchar" | "_write") {
            return Err(format!("unsupported native host symbol {}", call.symbol));
        }
        if !instruction_address(call.offset, &code.text)
            || call.offset > i32::MAX as u32
            || code.text.get(start..start + INSTRUCTION_SIZE) != Some(BL_ZERO.as_slice())
        {
            return Err("external relocation must name an aligned placeholder BL".into());
        }
        if calls.insert(call.offset, call.symbol.as_str()).is_some() {
            return Err("more than one relocation targets the same instruction".into());
        }
        names.insert(call.symbol.as_str());
    }

    let mut strings = vec![0];
    let symbols = std::iter::once("_main")
        .chain(names)
        .map(|name| {
            let string_offset = offset(strings.len())?;
            strings.extend_from_slice(name.as_bytes());
            strings.push(0);
            Ok((name, string_offset))
        })
        .collect::<Check<Vec<_>>>()?;

    let segment_size = SEGMENT_64_SIZE + 2 * SECTION_64_SIZE;
    let commands_size = segment_size + BUILD_VERSION_SIZE + SYMTAB_SIZE + DYSYMTAB_SIZE;
    let text_start = HEADER_SIZE + commands_size;
    let proof_start = add(text_start, code.text.len())?;
    let contents_end = add(proof_start, evidence.len())?;
    let relocations_start = align(contents_end, 4)?;
    let symbols_start = align(add(relocations_start, calls.len() * RELOCATION_SIZE)?, 8)?;
    let strings_start = add(symbols_start, symbols.len() * NLIST_64_SIZE)?;
    let file_size = add(strings_start, strings.len())?;
    offset(file_size)?;

    let mut object = Vec::with_capacity(file_size);
    words(
        &mut object,
        &[
            MH_MAGIC_64,
            CPU_TYPE_ARM64,
            0,
            MH_OBJECT,
            4,
            offset(commands_size)?,
            0,
            0,
        ],
    );

    // Relocatable objects describe both sections in one anonymous segment.
    // Omitting MH_SUBSECTIONS_VIA_SYMBOLS keeps internal branch distances fixed.
    words(&mut object, &[LC_SEGMENT_64, offset(segment_size)?]);
    name(&mut object, "");
    let contents_size = (contents_end - text_start) as u64;
    wide(
        &mut object,
        &[0, contents_size, text_start as u64, contents_size],
    );
    words(&mut object, &[7, 7, 2, 0]);
    section(
        &mut object,
        "__text",
        0,
        code.text.len(),
        [
            offset(text_start)?,
            2,
            if calls.is_empty() {
                0
            } else {
                offset(relocations_start)?
            },
            offset(calls.len())?,
            TEXT_ATTRIBUTES,
        ],
    );
    section(
        &mut object,
        "__trussproof",
        code.text.len(),
        evidence.len(),
        [offset(proof_start)?, 0, 0, 0, 0],
    );

    words(
        &mut object,
        &[
            LC_BUILD_VERSION,
            BUILD_VERSION_SIZE as u32,
            PLATFORM_MACOS,
            ARM64_MINIMUM_MACOS,
            0,
            0,
        ],
    );
    let symbol_count = offset(symbols.len())?;
    words(
        &mut object,
        &[
            LC_SYMTAB,
            SYMTAB_SIZE as u32,
            offset(symbols_start)?,
            symbol_count,
            offset(strings_start)?,
            offset(strings.len())?,
        ],
    );
    words(
        &mut object,
        &[
            LC_DYSYMTAB,
            DYSYMTAB_SIZE as u32,
            0,
            0,
            0,
            1,
            1,
            symbol_count - 1,
        ],
    );
    words(&mut object, &[0; 12]);

    debug_assert_eq!(object.len(), text_start);
    object.extend_from_slice(&code.text);
    object.extend_from_slice(evidence);
    object.resize(relocations_start, 0);
    for (at, symbol) in calls.into_iter().rev() {
        let index = symbols
            .iter()
            .position(|(name, _)| *name == symbol)
            .ok_or("missing symbol for branch relocation")?;
        words(&mut object, &[at, BRANCH26_EXTERNAL | index as u32]);
    }
    object.resize(symbols_start, 0);
    // nlist_64 order matches the indices embedded in relocation records.
    for (index, (_, name)) in symbols.into_iter().enumerate() {
        words(&mut object, &[name]);
        let main = index == 0;
        object.extend_from_slice(&[
            if main { N_SECT | N_EXT } else { N_EXT },
            u8::from(main),
            0,
            0,
        ]);
        wide(
            &mut object,
            &[if main {
                u64::from(code.entry_offset)
            } else {
                0
            }],
        );
    }
    debug_assert_eq!(object.len(), strings_start);
    object.extend_from_slice(&strings);
    debug_assert_eq!(object.len(), file_size);
    Ok(object)
}

fn instruction_address(at: u32, text: &[u8]) -> bool {
    (at as usize).is_multiple_of(INSTRUCTION_SIZE) && (at as usize) < text.len()
}

fn add(a: usize, b: usize) -> Check<usize> {
    a.checked_add(b)
        .ok_or_else(|| "Mach-O object layout overflow".into())
}

fn align(value: usize, alignment: usize) -> Check<usize> {
    Ok(add(value, alignment - 1)? & !(alignment - 1))
}

fn offset(value: usize) -> Check<u32> {
    u32::try_from(value).map_err(|_| "Mach-O object exceeds 32-bit file offsets".into())
}

fn words(out: &mut Vec<u8>, values: &[u32]) {
    for value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

fn wide(out: &mut Vec<u8>, values: &[u64]) {
    for value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

fn name(out: &mut Vec<u8>, value: &str) {
    debug_assert!(value.len() <= 16);
    out.extend_from_slice(value.as_bytes());
    out.resize(out.len() + 16 - value.len(), 0);
}

fn section(out: &mut Vec<u8>, label: &str, address: usize, size: usize, fields: [u32; 5]) {
    name(out, label);
    name(out, "__TEXT");
    wide(out, &[address as u64, size as u64]);
    words(out, &fields);
    words(out, &[0; 3]);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::asm::ExternalCall;

    fn object_code() -> ObjectCode {
        ObjectCode {
            text: [0x5280_0820_u32, 0x9400_0000, 0xd65f_03c0]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect(),
            entry_offset: 0,
            external_calls: vec![ExternalCall {
                offset: 4,
                symbol: "_putchar".into(),
            }],
        }
    }

    #[test]
    fn writes_text_evidence_and_external_branch_relocation() {
        let code = object_code();
        let image = write(&code, b"abc").unwrap();
        let at = |index| u32::from_le_bytes(image[index..index + 4].try_into().unwrap());
        assert_eq!(at(0), MH_MAGIC_64);
        assert_eq!(at(12), MH_OBJECT);
        let text = HEADER_SIZE + at(20) as usize;
        assert_eq!(&image[text..text + 12], code.text);
        assert_eq!(&image[text + 12..text + 15], b"abc");
        let relocations = align(text + 15, 4).unwrap();
        assert_eq!(at(relocations), 4);
        assert_eq!(at(relocations + 4), BRANCH26_EXTERNAL | 1);
        assert!(image.ends_with(b"\0_main\0_putchar\0"));
    }

    #[test]
    fn rejects_invalid_entry_duplicate_relocation_and_non_branch_site() {
        let mut code = object_code();
        code.entry_offset = 12;
        assert!(write(&code, b"").unwrap_err().contains("object entry"));
        code.entry_offset = 0;
        code.external_calls.push(ExternalCall {
            offset: 4,
            symbol: "_write".into(),
        });
        assert!(write(&code, b"").unwrap_err().contains("same instruction"));
        code.external_calls.truncate(1);
        code.external_calls[0].offset = 8;
        assert!(write(&code, b"").unwrap_err().contains("placeholder BL"));
    }
}
