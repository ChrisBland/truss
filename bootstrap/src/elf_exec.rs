// Copyright Bret Taylor

//! Emit a statically linked Linux AArch64 executable from assembled text.

use truss::digest::sha256;

use crate::{asm::ObjectCode, linux_runtime};

const ELF_HEADER_SIZE: usize = 64;
const PROGRAM_HEADER_SIZE: usize = 56;
const PROGRAM_HEADER_COUNT: usize = 2;
const TEXT_OFFSET: usize = ELF_HEADER_SIZE + PROGRAM_HEADER_COUNT * PROGRAM_HEADER_SIZE;
const ENTRY_SIZE: usize = 16;
const IMAGE_BASE: u64 = 0x40_0000;
const LOAD_ALIGNMENT: u64 = 64 * 1024;
const INSTRUCTION_SIZE: usize = 4;

pub fn link(code: &ObjectCode) -> Result<Vec<u8>, String> {
    if !code.external_calls.is_empty() {
        return Err("Linux assembly does not support host imports".into());
    }
    link_source(code)
}

pub(crate) fn link_source(code: &ObjectCode) -> Result<Vec<u8>, String> {
    let runtime = linux_runtime::Layout::from_code(code)?;
    let main = code.entry_offset as usize;
    if main >= code.text.len()
        || !main.is_multiple_of(INSTRUCTION_SIZE)
        || !code.text.len().is_multiple_of(INSTRUCTION_SIZE)
    {
        return Err("invalid Linux assembly text or entry point".into());
    }

    // Linux enters here without a return address. Call the existing assembly
    // dialect's _main as an ordinary function, then pass its result to exit.
    let prefix = runtime.entry_prefix();
    let text = TEXT_OFFSET + ENTRY_SIZE + std::mem::size_of_val(prefix);
    // The call follows any argument capture, so its distance to the text
    // stays the same with either entry sequence.
    let branch_words = (u64::from(code.entry_offset) + ENTRY_SIZE as u64) / 4;
    if branch_words >= 1 << 25 {
        return Err("Linux assembly entry point is out of branch range".into());
    }
    let entry = [
        0x9400_0000 | branch_words as u32, // bl _main
        0xd280_0ba8,                       // movz x8, #93 (Linux exit)
        0xd400_0001,                       // svc #0
        0xd420_0000,                       // brk #0 if exit returns
    ];

    let image_size = text
        .checked_add(runtime.end)
        .ok_or("Linux ELF image size overflow")?;
    let mut image = Vec::new();
    image
        .try_reserve_exact(image_size)
        .map_err(|error| format!("could not reserve Linux ELF image: {error}"))?;
    elf_header(&mut image);
    program_header(
        &mut image,
        1,
        5,
        IMAGE_BASE,
        image_size as u64,
        LOAD_ALIGNMENT,
    );
    program_header(&mut image, 0x6474_e551, 6, 0, 0, 16); // Non-executable stack.
    for instruction in prefix.iter().copied().chain(entry) {
        put32(&mut image, instruction);
    }
    image.extend_from_slice(&code.text);
    for (site, target) in runtime.bindings() {
        let displacement = (target - site) / 4;
        if displacement >= 1 << 25 {
            return Err("Linux runtime thunk is out of branch range".into());
        }
        let branch = 0x9400_0000 | displacement as u32;
        image[text + site..text + site + 4].copy_from_slice(&branch.to_le_bytes());
    }
    for (_, kind) in runtime.thunks() {
        for &instruction in kind.words() {
            put32(&mut image, instruction);
        }
    }
    if runtime.has_image_identity() {
        let at = image.len() - linux_runtime::IMAGE_IDENTITY_BYTES;
        let digest = sha256(&image[..at]);
        image[at..].copy_from_slice(&digest.as_bytes()[..linux_runtime::IMAGE_IDENTITY_BYTES]);
    }
    Ok(image)
}

fn elf_header(out: &mut Vec<u8>) {
    out.extend_from_slice(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
    put16(out, 2); // e_type: ET_EXEC
    put16(out, 183); // e_machine: EM_AARCH64
    put32(out, 1); // e_version
    put64(out, IMAGE_BASE + TEXT_OFFSET as u64); // e_entry
    put64(out, ELF_HEADER_SIZE as u64); // e_phoff
    put64(out, 0); // e_shoff
    put32(out, 0); // e_flags
    put16(out, ELF_HEADER_SIZE as u16);
    put16(out, PROGRAM_HEADER_SIZE as u16);
    put16(out, PROGRAM_HEADER_COUNT as u16);
    put16(out, 0); // e_shentsize
    put16(out, 0); // e_shnum
    put16(out, 0); // e_shstrndx
}

fn program_header(out: &mut Vec<u8>, kind: u32, flags: u32, address: u64, size: u64, align: u64) {
    put32(out, kind);
    put32(out, flags);
    put64(out, 0); // p_offset
    put64(out, address); // p_vaddr
    put64(out, address); // p_paddr
    put64(out, size); // p_filesz
    put64(out, size); // p_memsz
    put64(out, align);
}

fn put16(out: &mut Vec<u8>, value: u16) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}
