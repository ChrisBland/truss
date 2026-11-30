// Copyright Bret Taylor

#[cfg(target_os = "macos")]
pub(super) fn running_image_identity() -> Option<[u8; 16]> {
    unsafe extern "C" {
        fn _dyld_get_image_header(index: u32) -> *const u8;
    }

    const HEADER_BYTES: usize = 32;
    const COMMAND_HEADER_BYTES: usize = 8;
    const MACHO_64: u32 = 0xfeed_facf;
    const EXECUTABLE: u32 = 2;
    const UUID_COMMAND: u32 = 0x1b;
    const MAX_COMMAND_BYTES: usize = 16 * 1024 * 1024;

    fn word(bytes: &[u8], offset: usize) -> u32 {
        u32::from_le_bytes(bytes[offset..offset + 4].try_into().expect("Mach-O word"))
    }

    // dyld places the executable first. Its mapped Mach-O header and load
    // commands remain valid for the lifetime of the process.
    let image = unsafe { _dyld_get_image_header(0) };
    if image.is_null() {
        return None;
    }
    let header = unsafe { std::slice::from_raw_parts(image, HEADER_BYTES) };
    if word(header, 0) != MACHO_64 || word(header, 12) != EXECUTABLE {
        return None;
    }
    let count = word(header, 16) as usize;
    let size = word(header, 20) as usize;
    if size > MAX_COMMAND_BYTES || count > size / COMMAND_HEADER_BYTES {
        return None;
    }
    let mut remaining = unsafe { std::slice::from_raw_parts(image.add(HEADER_BYTES), size) };
    let mut uuid = None;
    for _ in 0..count {
        if remaining.len() < COMMAND_HEADER_BYTES {
            return None;
        }
        let kind = word(remaining, 0);
        let length = word(remaining, 4) as usize;
        if length < COMMAND_HEADER_BYTES || !length.is_multiple_of(COMMAND_HEADER_BYTES) {
            return None;
        }
        let (command, rest) = remaining.split_at_checked(length)?;
        if kind == UUID_COMMAND {
            let bytes: [u8; 16] = command[COMMAND_HEADER_BYTES..].try_into().ok()?;
            if bytes == [0; 16] || uuid.replace(bytes).is_some() {
                return None;
            }
        }
        remaining = rest;
    }
    if remaining.is_empty() { uuid } else { None }
}

#[cfg(target_os = "linux")]
pub(super) fn running_image_identity() -> Option<[u8; 16]> {
    let image = std::fs::read("/proc/self/exe").ok()?;
    if !image.starts_with(b"\x7fELF") {
        return None;
    }
    let digest = truss::digest::sha256(&image);
    digest.as_bytes()[..16].try_into().ok()
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
pub(super) fn running_image_identity() -> Option<[u8; 16]> {
    None
}
