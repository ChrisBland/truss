// Copyright Bret Taylor

//! Bind a scoped theorem to an actual function in a linked package.

use std::path::Path;

use truss::digest::{Digest, sha256};

use crate::{
    artifact, core_derivation,
    ir::{Function, Program},
    native_validate::{
        self,
        memory::{self, Premise, SliceSpec},
    },
    package::TARGET,
    verify_image,
};

pub fn verify(
    path: &Path,
    program: &Program,
    lock: Digest,
    source: Digest,
    function_name: &str,
) -> Result<String, String> {
    let bytes = artifact::read_bytes(path)?;
    verify_bytes(&bytes, program, lock, source, function_name)
}

fn verify_bytes(
    bytes: &[u8],
    program: &Program,
    lock: Digest,
    source: Digest,
    function_name: &str,
) -> Result<String, String> {
    let (scoped, ranges) = artifact::read_scoped_image(bytes, lock, source)?;
    let mut matches = program
        .functions
        .iter()
        .enumerate()
        .filter(|(_, function)| function.name == function_name);
    let (id, function) = matches
        .next()
        .ok_or_else(|| format!("unknown approved function {function_name}"))?;
    if matches.next().is_some() {
        return Err(format!(
            "approved function name {function_name} is ambiguous"
        ));
    }
    let linked =
        verify_image::bind_scoped(&scoped.image, program, &ranges, &scoped.external_calls)?;
    let range = linked.ranges.get(&id).ok_or_else(|| {
        format!("approved function {function_name} is outside the linked call graph")
    })?;
    let claim = if native_validate::admits(function) {
        native_validate::validate_composed(
            function,
            scoped.image.text,
            range.clone(),
            &linked.calls[&id],
            &program.functions,
        )
        .map_err(|error| format!("linked scalar body differs from {function_name}: {error}"))?;
        "scope selected scalar function's return, traps, local stack accesses, and ABI restoration\n\
         premises valid call with zero-extended scalar arguments and enough aligned writable stack\n"
            .to_owned()
    } else {
        memory_claim(&scoped.image, program, id, function, range.clone(), &linked)?
    };
    let image_digest = sha256(bytes);
    Ok(format!(
        "verified linked ARM64 body of {function_name} at __text+{:#x}..{:#x}\n\
         target {TARGET}\n\
         {claim}\
         establishing these premises is the caller's responsibility\n\
         image-sha256 {image_digest}\n\
         source-sha256 {source}\n\
         lock-sha256 {lock}",
        range.start, range.end,
    ))
}

fn memory_claim(
    image: &crate::linked::PureImage<'_>,
    program: &Program,
    id: usize,
    function: &Function,
    range: std::ops::Range<usize>,
    linked: &verify_image::LinkedFunctions,
) -> Result<String, String> {
    let function_name = &function.name;
    if function_name == "fingerprint_compositional"
        || (function_name == "fingerprint"
            && function.representation_scope.is_some()
            && core_derivation::check_fingerprint_model(program, id).is_ok())
    {
        return memory::byte_fingerprint::verify(image, program, id, linked).map_err(|error| {
            format!("linked byte fingerprint differs from {function_name}: {error}")
        });
    }
    if function_name == "publish_vacancy" {
        return memory::word_fill::verify_store(image, program, id, linked).map_err(|error| {
            format!("linked vacancy store differs from {function_name}: {error}")
        });
    }
    if memory::word_fill::admits(function) {
        return memory::word_fill::verify(image, program, id, linked)
            .map_err(|error| format!("linked word fill differs from {function_name}: {error}"));
    }
    if memory::record_probe::admits(function) {
        return memory::record_probe::verify(image, id, linked).map_err(|error| {
            format!("linked cyclic record probe differs from {function_name}: {error}")
        });
    }
    let cache_step = function_name == "proof_cache_decode_step";
    let premise = if cache_step || memory::is_byte_slice(function) {
        memory::verify_linked_slice(
            image,
            program,
            id,
            linked,
            cache_step.then_some(SliceSpec::CacheStep),
        )
    } else {
        memory::verify_record(image, program, id, range, linked)
    }
    .map_err(|error| format!("linked memory body differs from {function_name}: {error}"))?;
    let storage = match premise {
        Premise::ByteSlice => {
            "a readable initialized byte slice with a nonwrapping extent of the supplied length"
        }
        Premise::MutableByteSlice => {
            "an exclusive mutable borrow of a live initialized byte slice with a nonwrapping extent of the supplied length"
        }
        Premise::MutableRecord => {
            "a live initialized aligned record in its approved C1 layout and an exclusive mutable borrow"
        }
        Premise::ReadOnlyRecord => {
            "a live initialized aligned record in its approved C1 layout and a read-only borrow"
        }
    };
    let model = if cache_step {
        "model Lean CacheStep decoder, all four return fields\n"
    } else {
        ""
    };
    let requires = if function.proof.requires.is_empty() {
        ""
    } else {
        "premise selected function's declared requires clauses hold\n"
    };
    let frame = if memory::has_frame_guarantee(function) {
        "frame write occurrence matches the typed execution\n"
    } else {
        ""
    };
    Ok(format!(
        "scope selected function's returns, traps, memory bounds, effects, and final borrowed memory\n\
         {frame}\
         {model}\
         premises valid call with zero-extended scalar arguments, enough aligned writable stack for this function and its nested calls, and {storage}. Borrowed storage has representable addresses and is disjoint from those stack frames.\n\
         {requires}",
    ))
}

#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
#[path = "memory_artifact_tests.rs"]
mod tests;
