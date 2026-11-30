// Copyright Bret Taylor

//! Check a Truss-produced package image against independently loaded source.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::Read,
    ops::Range,
    path::Path,
};

use truss::digest::{Digest, sha256};

use crate::{
    host::Import,
    ir::{CALL_WORD_LIMIT, Program},
    linked, native_evidence,
    native_validate::{LinkedCall, memory},
    package::TARGET,
    verify_image,
};

const EVIDENCE_MAGIC: &[u8; 8] = b"TRUSSE\0\x01";
const IMPORT_RECORD: u32 = 1;
const PACKAGE_RECORD: u32 = 2;
const PACKAGE_HEADER_BYTES: usize = 68;

struct PackageEvidence<'a> {
    lock: &'a [u8; 32],
    source: &'a [u8; 32],
    functions: Vec<Range<usize>>,
}

pub(crate) fn package_evidence(
    lock: Digest,
    source: Digest,
    ranges: &[Range<usize>],
    imports: &BTreeSet<Import>,
) -> Result<Vec<u8>, String> {
    if ranges.is_empty() {
        return Err("invalid native function range count".into());
    }
    let count =
        u32::try_from(ranges.len()).map_err(|_| "native range count exceeds wire format")?;
    let size = ranges
        .len()
        .checked_mul(8)
        .and_then(|size| size.checked_add(PACKAGE_HEADER_BYTES))
        .and_then(|size| u32::try_from(size).ok())
        .ok_or("native range evidence exceeds wire format")?;
    let assumptions: BTreeSet<_> = imports
        .iter()
        .map(|import| import.symbol_assumption())
        .collect();
    // The set is bounded by the audited Import enum and its static names.
    let assumptions_size = 4 + assumptions.iter().map(|name| 4 + name.len()).sum::<usize>();
    let import_size = if assumptions.is_empty() {
        0
    } else {
        8 + assumptions_size
    };
    let capacity = (size as usize)
        .checked_add(20)
        .and_then(|capacity| capacity.checked_add(import_size))
        .ok_or("native range evidence exceeds the address space")?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(capacity)
        .map_err(|_| "could not allocate native range evidence")?;
    bytes.extend_from_slice(EVIDENCE_MAGIC);
    bytes.extend_from_slice(&(1_u32 + u32::from(import_size != 0)).to_le_bytes());
    if import_size != 0 {
        bytes.extend_from_slice(&IMPORT_RECORD.to_le_bytes());
        bytes.extend_from_slice(&(assumptions_size as u32).to_le_bytes());
        bytes.extend_from_slice(&(assumptions.len() as u32).to_le_bytes());
        for name in assumptions {
            bytes.extend_from_slice(&(name.len() as u32).to_le_bytes());
            bytes.extend_from_slice(name.as_bytes());
        }
    }
    bytes.extend_from_slice(&PACKAGE_RECORD.to_le_bytes());
    bytes.extend_from_slice(&size.to_le_bytes());
    bytes.extend_from_slice(lock.as_bytes());
    bytes.extend_from_slice(source.as_bytes());
    bytes.extend_from_slice(&count.to_le_bytes());
    for range in ranges {
        let start =
            u32::try_from(range.start).map_err(|_| "native range start exceeds capacity")?;
        let length = range
            .end
            .checked_sub(range.start)
            .and_then(|length| u32::try_from(length).ok())
            .filter(|&length| length != 0 && length.is_multiple_of(4))
            .ok_or("invalid native range length")?;
        if !start.is_multiple_of(4) {
            return Err("unaligned native range start".into());
        }
        bytes.extend_from_slice(&start.to_le_bytes());
        bytes.extend_from_slice(&length.to_le_bytes());
    }
    Ok(bytes)
}

impl<'a> PackageEvidence<'a> {
    fn read(bytes: &'a [u8], imports: BTreeSet<String>) -> Result<Self, String> {
        let has_imports = !imports.is_empty();
        let records = bytes
            .strip_prefix(EVIDENCE_MAGIC)
            .ok_or("missing Truss package evidence")?;
        let (count, records) = records
            .split_first_chunk::<4>()
            .ok_or("truncated Truss package evidence header")?;
        if u32::from_le_bytes(*count) != 1 + u32::from(has_imports) {
            return Err("unexpected Truss package evidence record count".into());
        }
        let records = if has_imports {
            let (header, payload) = records
                .split_first_chunk::<8>()
                .ok_or("truncated Truss import evidence header")?;
            let [tag, size] = header.as_chunks::<4>().0 else {
                unreachable!()
            };
            if u32::from_le_bytes(*tag) != IMPORT_RECORD {
                return Err("missing Truss import evidence".into());
            }
            let (assumptions, rest) = payload
                .split_at_checked(u32::from_le_bytes(*size) as usize)
                .ok_or("truncated Truss import evidence")?;
            check_import_assumptions(assumptions, imports)?;
            rest
        } else {
            records
        };
        let (header, payload) = records
            .split_first_chunk::<8>()
            .ok_or("truncated Truss package evidence record")?;
        let [tag, size] = header.as_chunks::<4>().0 else {
            unreachable!("fixed-size evidence record");
        };
        if u32::from_le_bytes(*tag) != PACKAGE_RECORD {
            return Err("missing Truss package evidence record".into());
        }
        if u32::from_le_bytes(*size) as usize != payload.len() {
            return Err("Truss package evidence length mismatch".into());
        }
        let (lock, rest) = payload
            .split_first_chunk::<32>()
            .ok_or("truncated package lock identity")?;
        let (source, rest) = rest
            .split_first_chunk::<32>()
            .ok_or("truncated package source identity")?;
        let (count, ranges) = rest
            .split_first_chunk::<4>()
            .ok_or("missing native function ranges")?;
        let count = u32::from_le_bytes(*count) as usize;
        if count == 0 || ranges.len() % 8 != 0 || count != ranges.len() / 8 {
            return Err("invalid native function range count".into());
        }
        let mut functions = Vec::new();
        functions
            .try_reserve_exact(count)
            .map_err(|_| "could not allocate native function ranges")?;
        for row in ranges.as_chunks::<8>().0 {
            let (start, length) = row.split_first_chunk::<4>().unwrap();
            let start = u32::from_le_bytes(*start) as usize;
            let length = u32::from_le_bytes(length.try_into().unwrap()) as usize;
            let end = start
                .checked_add(length)
                .ok_or("native function range overflow")?;
            if length == 0 || !start.is_multiple_of(4) || !length.is_multiple_of(4) {
                return Err("unaligned or empty native function range".into());
            }
            functions.push(start..end);
        }
        Ok(Self {
            lock,
            source,
            functions,
        })
    }
}

fn check_import_assumptions(bytes: &[u8], mut expected: BTreeSet<String>) -> Result<(), String> {
    let mismatch = "recorded host assumptions differ from the linked imports";
    let (count, mut names) = bytes.split_first_chunk::<4>().ok_or(mismatch)?;
    if u32::from_le_bytes(*count) as usize != expected.len() {
        return Err(mismatch.into());
    }
    while !expected.is_empty() {
        let (length, tail) = names.split_first_chunk::<4>().ok_or(mismatch)?;
        let (name, rest) = tail
            .split_at_checked(u32::from_le_bytes(*length) as usize)
            .ok_or(mismatch)?;
        let name = std::str::from_utf8(name).map_err(|_| mismatch)?;
        let name = match name {
            "darwin.libSystem.bind.ipv4-address.v1" => "darwin.libSystem.bind.socket-address.v1",
            "darwin.libSystem.getsockname.ipv4-address.v1" => {
                "darwin.libSystem.getsockname.socket-address.v1"
            }
            "darwin.libSystem.connect.ipv4-address.v1" => {
                "darwin.libSystem.connect.socket-address.v1"
            }
            "darwin.libSystem.setsockopt.reuse-address.v1" => {
                "darwin.libSystem.setsockopt.socket-option.v1"
            }
            name => name,
        };
        if !expected.remove(name) {
            return Err(mismatch.into());
        }
        names = rest;
    }
    if !names.is_empty() {
        return Err(mismatch.into());
    }
    Ok(())
}

pub fn verify(
    path: &Path,
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<String, String> {
    let bytes = read_bytes(path)?;
    Ok(verify_program_bytes(&bytes, program, lock, source)?.report)
}

pub fn read_bytes(path: &Path) -> Result<Vec<u8>, String> {
    let file = File::open(path).map_err(|error| format!("{}: {error}", path.display()))?;
    read_file(path, file)
}

pub(crate) fn read_file(path: &Path, mut file: File) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    // Reserve from the observed extent, but still read to EOF: an input may
    // change while it is read, and evidence validation applies to the bytes
    // actually captured. Do not impose a compiler-generation size ceiling.
    if let Ok(metadata) = file.metadata() {
        let length = usize::try_from(metadata.len())
            .map_err(|_| format!("{}: image exceeds the address space", path.display()))?;
        bytes
            .try_reserve_exact(length)
            .map_err(|_| format!("{}: could not allocate executable input", path.display()))?;
    }
    let mut chunk = [0; 64 * 1024];
    loop {
        let count = match file.read(&mut chunk) {
            Ok(count) => count,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(format!("{}: {error}", path.display())),
        };
        if count == 0 {
            break;
        }
        bytes
            .try_reserve(count)
            .map_err(|_| format!("{}: could not grow executable input", path.display()))?;
        bytes.extend_from_slice(&chunk[..count]);
    }
    Ok(bytes)
}

pub fn read_image(
    bytes: &[u8],
    lock: Digest,
    source: Digest,
) -> Result<(linked::PureImage<'_>, Vec<Range<usize>>), String> {
    let image = linked::pure_image(bytes)?;
    let ranges = approved_ranges(&image, lock, source, BTreeSet::new())?;
    Ok((image, ranges))
}

pub fn read_scoped_image(
    bytes: &[u8],
    lock: Digest,
    source: Digest,
) -> Result<(linked::ScopedImage<'_>, Vec<Range<usize>>), String> {
    let linked = linked::scoped_image(bytes)?;
    let ranges = approved_scoped_ranges(&linked, lock, source)?;
    Ok((linked, ranges))
}

pub(crate) fn approved_scoped_ranges(
    linked: &linked::ScopedImage<'_>,
    lock: Digest,
    source: Digest,
) -> Result<Vec<Range<usize>>, String> {
    approved_ranges(
        &linked.image,
        lock,
        source,
        linked.external_calls.values().copied().collect(),
    )
}

fn approved_ranges(
    image: &linked::PureImage<'_>,
    lock: Digest,
    source: Digest,
    imports: BTreeSet<Import>,
) -> Result<Vec<Range<usize>>, String> {
    let (wire, native) = native_evidence::split(image.evidence);
    if native.is_some() && !imports.iter().copied().any(native_evidence::managed_import) {
        return Err("unexpected native lock identity on an ordinary image".into());
    }
    let evidence = PackageEvidence::read(
        wire,
        imports.into_iter().map(Import::symbol_assumption).collect(),
    )?;
    if evidence.lock != lock.as_bytes() {
        return Err("executable lock identity differs from the approved package.lock".into());
    }
    if evidence.source != source.as_bytes() {
        return Err("executable source identity differs from the approved package sources".into());
    }
    Ok(evidence.functions)
}

pub struct VerifiedArtifact<'a> {
    pub text: &'a [u8],
    pub ranges: BTreeMap<usize, Range<usize>>,
    pub calls: BTreeMap<usize, Vec<LinkedCall>>,
    pub report: String,
}

#[derive(Default)]
struct CallCoverage {
    borrowed: bool,
    stack_arguments: bool,
    indirect_results: bool,
}

impl CallCoverage {
    fn of(program: &Program, ranges: &BTreeMap<usize, Range<usize>>) -> Self {
        let mut coverage = Self::default();
        for &id in ranges.keys() {
            let function = &program.functions[id];
            let parameters = &function.locals[..function.parameters];
            coverage.borrowed |= parameters.iter().any(|ty| ty.borrow_mutability().is_some());
            coverage.stack_arguments |=
                parameters.iter().map(|ty| ty.words()).sum::<usize>() > CALL_WORD_LIMIT;
            coverage.indirect_results |= function.result.words() > CALL_WORD_LIMIT;
        }
        coverage
    }

    fn wide(&self) -> bool {
        self.stack_arguments || self.indirect_results
    }

    fn closed_report(&self) -> (String, String) {
        let heading = if self.wide() {
            "verified main and its linked wide calls"
        } else if self.borrowed {
            "verified main and its linked borrowed calls"
        } else {
            "verified main's closed execution"
        };
        let mut properties = vec!["one closed import-free entry execution"];
        properties.push(match (self.stack_arguments, self.indirect_results) {
            (true, true) => "linked stack arguments and indirect results",
            (true, false) => "linked stack arguments",
            (false, true) => "linked indirect results",
            (false, false) => "linked register call ABI",
        });
        if self.borrowed {
            properties.push("borrowed storage and effects");
        }
        properties.push("return or trap");
        (
            heading.into(),
            format!(
                "{}\npremises uninterrupted ARM64 execution and mapped, aligned stack space",
                properties.join(", ")
            ),
        )
    }
}

pub fn verify_program_bytes<'a>(
    bytes: &'a [u8],
    program: &Program,
    lock: Digest,
    source: Digest,
) -> Result<VerifiedArtifact<'a>, String> {
    let (image, ranges) = read_image(bytes, lock, source)?;
    let mut linked = verify_image::bind(&image, program, &ranges)?;
    let caller = program
        .functions
        .get(program.executable_entry()?)
        .ok_or("approved package has no process entry")?;
    let call_shapes = CallCoverage::of(program, &linked.ranges);
    let contains_inline_rotate = linked
        .calls
        .values()
        .flatten()
        .any(|site| site.rotate.is_some());
    let (heading, scope) = if call_shapes.wide() || call_shapes.borrowed || contains_inline_rotate {
        let executed = memory::verify_program(&image, program, &linked.ranges, &linked.calls)?;
        linked.ranges.retain(|id, _| executed.contains(id));
        CallCoverage::of(program, &linked.ranges).closed_report()
    } else {
        verify_image::verify_scalar(&image, program, &linked)?;
        let heading = if let [callee] = caller.calls.as_slice() {
            format!(
                "verified main's call to {}",
                program.functions[*callee].name
            )
        } else {
            "verified main and its scalar call graph".into()
        };
        (
            heading,
            "import-free entry call graph with scalar inputs satisfying declared preconditions"
                .into(),
        )
    };
    let functions = linked
        .ranges
        .iter()
        .map(|(&id, range)| {
            format!(
                "function {} at __text+{:#x}..{:#x}\n",
                program.functions[id].name, range.start, range.end
            )
        })
        .collect::<String>();
    let image_digest = sha256(bytes);
    let report = format!(
        "{heading}\n\
         target {TARGET}\n\
         scope {scope}\n\
         {functions}\
         image-sha256 {image_digest}\n\
         source-sha256 {source}\n\
         lock-sha256 {lock}"
    );
    Ok(VerifiedArtifact {
        text: image.text,
        ranges: linked.ranges,
        calls: linked.calls,
        report,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn socket_import_evidence_accepts_legacy_ipv4_labels() {
        let imports = [
            Import::BindIpv4,
            Import::GetSocketNameIpv4,
            Import::SocketConnect,
        ];
        let expected = || imports.map(Import::symbol_assumption).into_iter().collect();
        let encode = |names: [String; 3]| {
            let mut bytes = 3u32.to_le_bytes().to_vec();
            for name in names {
                bytes.extend_from_slice(&(name.len() as u32).to_le_bytes());
                bytes.extend_from_slice(name.as_bytes());
            }
            bytes
        };
        let legacy = imports.map(Import::assumption);
        assert!(check_import_assumptions(&encode(legacy.clone()), expected()).is_ok());
        assert!(
            check_import_assumptions(&encode(imports.map(Import::symbol_assumption)), expected())
                .is_ok()
        );
        let [bind, _, connect] = legacy;
        let duplicate = [bind, Import::BindIpv4.symbol_assumption(), connect];
        assert!(check_import_assumptions(&encode(duplicate), expected()).is_err());
    }

    #[test]
    fn evidence_ranges_are_bounded_by_the_wire_payload_not_an_old_compiler_table() {
        let lock = sha256(b"lock");
        let source = sha256(b"source");
        let ranges: Vec<_> = (0..4096).map(|index| 4 * index..4 * (index + 1)).collect();
        let mut bytes = package_evidence(lock, source, &ranges, &BTreeSet::new()).unwrap();
        let evidence = PackageEvidence::read(&bytes, BTreeSet::new()).unwrap();
        assert_eq!(evidence.functions, ranges);
        // The declared count must fit the bytes already validated as the
        // record payload before any range-vector allocation is attempted.
        let count_at = 20 + 64;
        bytes[count_at..count_at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(
            PackageEvidence::read(&bytes, BTreeSet::new())
                .err()
                .unwrap()
                .contains("invalid native function range count")
        );
    }

    #[test]
    fn executable_input_can_exceed_the_former_two_megabyte_limit() {
        let path = std::env::temp_dir().join(format!("truss-large-image-{}", std::process::id()));
        let bytes = vec![37; 3 * 1024 * 1024];
        std::fs::write(&path, &bytes).unwrap();
        let actual = read_bytes(&path).unwrap();
        std::fs::remove_file(path).unwrap();
        assert_eq!(actual, bytes);
    }
}
