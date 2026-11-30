// Copyright Bret Taylor

//! Replay an entire approved family of program obligations in site order.

use super::{Check, Input, Judgment, MAX_PROOF_BYTES, MAX_SUBJECT_BYTES, prove_checked, sha256};

pub(super) const SUBJECT: &[u8; 8] = b"TRJDS\x01\0\0";
const PROOF: &[u8; 8] = b"TRBPF\x01\0\0";
const HEADER: usize = 42;
pub(crate) const MAX_ROOTS: usize = 64;
pub(super) const MAX_SUBJECT: usize = HEADER + MAX_ROOTS * (2 + MAX_SUBJECT_BYTES);
pub(super) const MAX_PROOF: usize = HEADER + MAX_ROOTS * (2 + MAX_PROOF_BYTES);

pub(super) fn encode(seal: &[u8; 32], roots: &[Vec<u8>]) -> Check<Vec<u8>> {
    if roots.is_empty() || roots.len() > MAX_ROOTS {
        return Err("portable obligation count is invalid".into());
    }
    let mut subject = SUBJECT.to_vec();
    subject.extend_from_slice(seal);
    subject.extend_from_slice(&(roots.len() as u16).to_le_bytes());
    for root in roots {
        if root.is_empty() || root.len() > MAX_SUBJECT_BYTES {
            return Err("invalid portable obligation fragment size".into());
        }
        subject.extend_from_slice(&(root.len() as u16).to_le_bytes());
        subject.extend_from_slice(root);
    }
    Ok(subject)
}

pub(crate) fn roots(subject: &[u8]) -> Check<Vec<&[u8]>> {
    let mut input = Input(subject);
    if input.take(8)? != SUBJECT {
        return Err("unknown portable obligation format".into());
    }
    // The approved context binds the typed program that supplied the roots.
    // Only its independently supplied projection gives the seal meaning.
    input.take(32)?;
    let count = input.word()?;
    if count == 0 || count > MAX_ROOTS {
        return Err("portable obligation count is invalid".into());
    }
    let mut roots = Vec::with_capacity(count);
    for _ in 0..count {
        roots.push(fragment(&mut input, MAX_SUBJECT_BYTES)?);
    }
    input.finish()?;
    Ok(roots)
}

fn fragment<'a>(input: &mut Input<'a>, limit: usize) -> Check<&'a [u8]> {
    let size = input.word()?;
    if size == 0 || size > limit {
        return Err("invalid portable obligation fragment size".into());
    }
    input.take(size)
}

pub(super) fn prove(subject: &[u8]) -> Check<Vec<u8>> {
    let roots = roots(subject)?;
    let mut bytes = PROOF.to_vec();
    bytes.extend_from_slice(sha256(subject).as_bytes());
    bytes.extend_from_slice(&(roots.len() as u16).to_le_bytes());
    for root in roots {
        let proof = prove_checked(root)?;
        bytes.extend_from_slice(&(proof.len() as u16).to_le_bytes());
        bytes.extend_from_slice(&proof);
    }
    Ok(bytes)
}

pub(super) fn replay(subject: &[u8], proof: &[u8]) -> Check<()> {
    let roots = roots(subject)?;
    let mut input = Input(proof);
    if input.take(8)? != PROOF || input.take(32)? != sha256(subject).as_bytes() {
        return Err("portable proof does not bind the approved obligation family".into());
    }
    if input.word()? != roots.len() {
        return Err("portable proof does not cover the approved obligation count".into());
    }
    for root in roots {
        Judgment::decode(root)?.replay(fragment(&mut input, MAX_PROOF_BYTES)?, root)?;
    }
    input.finish()
}
