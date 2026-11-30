// Copyright Bret Taylor

//! Scalable receipts made from bounded, independently replayable wire chunks.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::sync::Arc;

use truss::digest::{Digest, sha256};

use crate::diagnostic::{Code, Diagnostic};
use crate::linear::{self, Certificate, Linear};

const MAGIC: &[u8; 8] = b"TRAFP\x01\0\0";
const BUNDLE_MAGIC: &[u8; 8] = b"TRAFP\x02\0\0";
const WORK_MAGIC: &[u8; 8] = b"TRAWORK\x01";
const OBLIGATION_DOMAIN: &[u8] = b"truss-affine-inequality-obligation-v1\0";
const PORTABLE_DOMAIN: &[u8] = b"truss-portable-affine-inequality-obligation-v1\0";
pub(crate) const MAX_CACHE_BYTES: usize = 4 * 1024 * 1024;
pub(crate) const MAX_WORK_BYTES: usize = 16 * 1024 * 1024;
const MAX_ENTRIES: usize = 32768;
const MAX_TOTAL_STEPS: usize = 1_048_576;
const HEADER_BYTES: usize = MAGIC.len() + 4;
const ENTRY_HEADER_BYTES: usize = 32 + 4;

type Check<T> = Result<T, String>;
type Key = [u8; 32];

pub(crate) struct Cache {
    entries: BTreeMap<Key, Certificate>,
    used: BTreeSet<Key>,
    encoded_len: usize,
    steps: usize,
    receipt_exhausted: bool,
    replay_only: bool,
    portable_symbols: bool,
    portable_candidates: bool,
    direct_assumptions: bool,
    work: Option<ProofWork>,
}

struct ProofWork {
    scopes: Vec<Digest>,
    active: usize,
    previous: BTreeMap<Key, Certificate>,
    previous_count: usize,
    checked: BTreeMap<Key, CheckedWork>,
    counts: Vec<WorkCount>,
    session: Option<Arc<BTreeMap<Key, Certificate>>>,
    session_replayed: usize,
}

struct CheckedWork {
    obligation: Key,
    replayed: bool,
    scope: usize,
}

/// Reuse work within a command. Each caller candidate must replay against the
/// current obligation. Contract acceptances require the exact checked inputs.
#[derive(Default)]
pub(crate) struct ProofSession {
    candidates: Arc<BTreeMap<Key, Certificate>>,
    pub(crate) replayed: usize,
    pub(crate) contracts: crate::package_proof::ContractAcceptances,
}

impl ProofSession {
    pub(crate) fn remember(&mut self, cache: &Cache) {
        let Some(work) = &cache.work else { return };
        let mut bytes = HEADER_BYTES;
        let mut candidates = BTreeMap::new();
        for entry in work.checked.values().filter(|entry| entry.scope == 0) {
            let certificate = &cache.entries[&entry.obligation];
            bytes += ENTRY_HEADER_BYTES + certificate.encoded_len();
            if bytes > MAX_WORK_BYTES {
                break;
            }
            candidates.insert(entry.obligation, certificate.clone());
        }
        self.candidates = Arc::new(candidates);
        self.replayed = work.session_replayed;
    }
}

struct ChunkExtent {
    bytes: usize,
    entries: usize,
    steps: usize,
}

impl ChunkExtent {
    fn empty() -> Self {
        Self {
            bytes: HEADER_BYTES,
            entries: 0,
            steps: 0,
        }
    }

    fn needs_split(&self, bytes: usize, steps: usize) -> bool {
        self.entries != 0
            && (self.entries == MAX_ENTRIES
                || self.bytes + bytes > MAX_CACHE_BYTES
                || self.steps + steps > MAX_TOTAL_STEPS)
    }

    fn push(&mut self, bytes: usize, steps: usize) {
        self.bytes += bytes;
        self.entries += 1;
        self.steps += steps;
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct WorkCount {
    pub replayed: usize,
    pub searched: usize,
}

impl ProofWork {
    fn scoped_key(&self, obligation: Key) -> Key {
        let mut bytes = [0_u8; 64];
        bytes[..32].copy_from_slice(self.scopes[self.active].as_bytes());
        bytes[32..].copy_from_slice(&obligation);
        *sha256(&bytes).as_bytes()
    }
}

impl Default for Cache {
    fn default() -> Self {
        Self {
            entries: BTreeMap::new(),
            used: BTreeSet::new(),
            encoded_len: HEADER_BYTES,
            steps: 0,
            receipt_exhausted: false,
            replay_only: false,
            portable_symbols: false,
            portable_candidates: false,
            direct_assumptions: false,
            work: None,
        }
    }
}

impl Cache {
    pub(crate) fn with_work(scopes: Vec<Digest>, bytes: &[u8]) -> Self {
        let previous = (bytes.len() <= MAX_WORK_BYTES)
            .then(|| bytes.strip_prefix(WORK_MAGIC))
            .flatten()
            .and_then(|bytes| Self::decode(bytes).ok())
            .map_or_else(BTreeMap::new, |cache| cache.entries);
        let counts = vec![WorkCount::default(); scopes.len()];
        Self {
            work: Some(ProofWork {
                scopes,
                active: 0,
                previous_count: previous.len(),
                previous,
                checked: BTreeMap::new(),
                counts,
                session: None,
                session_replayed: 0,
            }),
            ..Self::default()
        }
    }

    pub(crate) fn enter_scope(&mut self, provider: Option<usize>) {
        if let Some(work) = &mut self.work {
            work.active = provider.map_or(0, |index| index + 1);
        }
    }

    pub(crate) fn use_session(&mut self, session: &ProofSession) {
        if let Some(work) = &mut self.work {
            work.session = Some(session.candidates.clone());
        }
    }

    pub(crate) fn work_counts(&self) -> &[WorkCount] {
        self.work
            .as_ref()
            .map_or(&[], |work| work.counts.as_slice())
    }

    pub(crate) fn updated_work(&self) -> Option<Vec<u8>> {
        self.bounded_work(MAX_WORK_BYTES)
    }

    fn bounded_work(&self, limit: usize) -> Option<Vec<u8>> {
        let work = self.work.as_ref()?;
        let replayed = work.checked.values().filter(|entry| entry.replayed).count();
        if limit < WORK_MAGIC.len() + HEADER_BYTES
            || (work.previous_count == replayed && work.checked.len() == replayed)
        {
            return None;
        }

        let mut chunk = ChunkExtent::empty();
        let mut framing = WORK_MAGIC.len();
        let mut snapshot_bytes = HEADER_BYTES;
        let mut retained = 0;
        let mut retained_replays = 0;
        for checked in work.checked.values() {
            let certificate = &self.entries[&checked.obligation];
            let bytes = ENTRY_HEADER_BYTES + certificate.encoded_len();
            let steps = certificate.step_count();
            if chunk.needs_split(bytes, steps) {
                if framing == WORK_MAGIC.len() {
                    // The first split adds the bundle header and first chunk length.
                    framing += BUNDLE_MAGIC.len() + 2 * size_of::<u64>();
                }
                framing += size_of::<u64>() + HEADER_BYTES;
                chunk = ChunkExtent::empty();
            }
            if framing + snapshot_bytes + bytes > limit {
                break;
            }
            chunk.push(bytes, steps);
            snapshot_bytes += bytes;
            retained += 1;
            retained_replays += usize::from(checked.replayed);
        }
        if work.previous_count == retained_replays && retained == retained_replays {
            return None;
        }
        let mut snapshot = Self::default();
        for (&scoped, checked) in work.checked.iter().take(retained) {
            snapshot.insert(scoped, self.entries[&checked.obligation].clone());
        }
        let mut bytes = WORK_MAGIC.to_vec();
        bytes.extend_from_slice(&snapshot.encode());
        debug_assert!(bytes.len() <= limit);
        Some(bytes)
    }

    pub(crate) fn decode(mut bytes: &[u8]) -> Check<Self> {
        if bytes.starts_with(MAGIC) {
            return Self::decode_chunk(bytes);
        }
        if take(&mut bytes)? != *BUNDLE_MAGIC {
            return Err("unknown affine proof cache format".into());
        }
        let count = u64::from_le_bytes(take(&mut bytes)?);
        if count == 0 || count > (bytes.len() / (8 + HEADER_BYTES)) as u64 {
            return Err("invalid affine proof cache chunk count".into());
        }
        let mut result = Self::default();
        for _ in 0..count {
            let len = usize::try_from(u64::from_le_bytes(take(&mut bytes)?))
                .map_err(|_| "affine proof cache chunk extent is not representable")?;
            if !(HEADER_BYTES..=MAX_CACHE_BYTES).contains(&len) {
                return Err("invalid affine proof cache chunk extent".into());
            }
            let (chunk, rest) = bytes
                .split_at_checked(len)
                .ok_or("truncated affine proof cache chunk")?;
            bytes = rest;
            result.append_chunk(Self::decode_chunk(chunk)?)?;
        }
        if !bytes.is_empty() {
            return Err("trailing bytes in affine proof cache".into());
        }
        Ok(result)
    }

    /// Import one bounded chunk at a time. A hostile declared length cannot
    /// cause an allocation larger than the existing wire chunk budget.
    pub(crate) fn read_from(mut reader: impl Read) -> Check<Self> {
        let mut magic = [0; 8];
        reader
            .read_exact(&mut magic)
            .map_err(|error| format!("affine proof cache header: {error}"))?;
        if magic == *MAGIC {
            let mut bytes = magic.to_vec();
            reader
                .take(MAX_CACHE_BYTES as u64 + 1)
                .read_to_end(&mut bytes)
                .map_err(|error| format!("affine proof cache: {error}"))?;
            return Self::decode_chunk(&bytes);
        }
        if magic != *BUNDLE_MAGIC {
            return Err("unknown affine proof cache format".into());
        }
        let mut word = [0; 8];
        reader
            .read_exact(&mut word)
            .map_err(|error| format!("affine proof cache chunk count: {error}"))?;
        let count = u64::from_le_bytes(word);
        if count == 0 {
            return Err("invalid affine proof cache chunk count".into());
        }
        let mut result = Self::default();
        for _ in 0..count {
            reader
                .read_exact(&mut word)
                .map_err(|error| format!("affine proof cache chunk extent: {error}"))?;
            let len = usize::try_from(u64::from_le_bytes(word))
                .map_err(|_| "affine proof cache chunk extent is not representable")?;
            if !(HEADER_BYTES..=MAX_CACHE_BYTES).contains(&len) {
                return Err("invalid affine proof cache chunk extent".into());
            }
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(len)
                .map_err(|error| format!("affine proof cache allocation: {error}"))?;
            bytes.resize(len, 0);
            reader
                .read_exact(&mut bytes)
                .map_err(|error| format!("affine proof cache chunk: {error}"))?;
            result.append_chunk(Self::decode_chunk(&bytes)?)?;
        }
        if reader
            .read(&mut word[..1])
            .map_err(|error| format!("affine proof cache trailer: {error}"))?
            != 0
        {
            return Err("trailing bytes in affine proof cache".into());
        }
        Ok(result)
    }

    fn append_chunk(&mut self, chunk: Self) -> Check<()> {
        let Some((first, _)) = chunk.entries.first_key_value() else {
            return Err("empty affine proof cache chunk".into());
        };
        if self
            .entries
            .last_key_value()
            .is_some_and(|(previous, _)| previous >= first)
        {
            return Err("affine proof cache keys are duplicated or unordered across chunks".into());
        }
        self.merge(chunk)
    }

    fn decode_chunk(mut bytes: &[u8]) -> Check<Self> {
        let encoded_len = bytes.len();
        if encoded_len > MAX_CACHE_BYTES {
            return Err("affine proof cache exceeds the byte limit".into());
        }
        if take(&mut bytes)? != *MAGIC {
            return Err("unknown affine proof cache format".into());
        }
        let count = u32::from_le_bytes(take(&mut bytes)?) as usize;
        if count > MAX_ENTRIES || count > bytes.len() / ENTRY_HEADER_BYTES {
            return Err("invalid affine proof cache entry count".into());
        }
        let mut entries = BTreeMap::new();
        let mut previous = None;
        let mut steps = 0;
        for _ in 0..count {
            let key = take(&mut bytes)?;
            if previous.is_some_and(|prior| prior >= key) {
                return Err("affine proof cache keys are duplicated or unordered".into());
            }
            previous = Some(key);
            let len = u32::from_le_bytes(take(&mut bytes)?) as usize;
            let (certificate, rest) = bytes
                .split_at_checked(len)
                .ok_or("truncated affine proof cache entry")?;
            bytes = rest;
            let certificate = Certificate::decode(certificate)?;
            steps += certificate.step_count();
            if steps > MAX_TOTAL_STEPS {
                return Err("affine proof cache exceeds the total step limit".into());
            }
            entries.insert(key, certificate);
        }
        if !bytes.is_empty() {
            return Err("trailing bytes in affine proof cache".into());
        }
        Ok(Self {
            entries,
            used: BTreeSet::new(),
            encoded_len,
            steps,
            receipt_exhausted: false,
            replay_only: false,
            portable_symbols: false,
            portable_candidates: false,
            direct_assumptions: false,
            work: None,
        })
    }

    pub(crate) fn encode(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(self.encoded_len);
        if self.entries.len() > MAX_ENTRIES
            || self.encoded_len > MAX_CACHE_BYTES
            || self.steps > MAX_TOTAL_STEPS
        {
            bytes.extend_from_slice(BUNDLE_MAGIC);
            bytes.extend_from_slice(&0_u64.to_le_bytes());
            let mut chunks = 0_u64;
            let mut start = bytes.len();
            bytes.extend_from_slice(&0_u64.to_le_bytes());
            bytes.extend_from_slice(MAGIC);
            bytes.extend_from_slice(&0_u32.to_le_bytes());
            let mut chunk = ChunkExtent::empty();
            for (key, certificate) in &self.entries {
                let added = ENTRY_HEADER_BYTES + certificate.encoded_len();
                let steps = certificate.step_count();
                if chunk.needs_split(added, steps) {
                    Self::finish_chunk(&mut bytes, start, chunk.entries);
                    chunks += 1;
                    start = bytes.len();
                    bytes.extend_from_slice(&0_u64.to_le_bytes());
                    bytes.extend_from_slice(MAGIC);
                    bytes.extend_from_slice(&0_u32.to_le_bytes());
                    chunk = ChunkExtent::empty();
                }
                bytes.extend_from_slice(key);
                bytes.extend_from_slice(&(certificate.encoded_len() as u32).to_le_bytes());
                certificate.encode_into(&mut bytes);
                chunk.push(added, steps);
            }
            Self::finish_chunk(&mut bytes, start, chunk.entries);
            chunks += 1;
            bytes[8..16].copy_from_slice(&chunks.to_le_bytes());
            return bytes;
        }
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&(self.entries.len() as u32).to_le_bytes());
        for (key, certificate) in &self.entries {
            bytes.extend_from_slice(key);
            bytes.extend_from_slice(&(certificate.encoded_len() as u32).to_le_bytes());
            certificate.encode_into(&mut bytes);
        }
        debug_assert_eq!(bytes.len(), self.encoded_len);
        bytes
    }

    fn finish_chunk(bytes: &mut [u8], start: usize, count: usize) {
        let len = bytes.len() - start - 8;
        bytes[start..start + 8].copy_from_slice(&(len as u64).to_le_bytes());
        bytes[start + 16..start + 20].copy_from_slice(&(count as u32).to_le_bytes());
    }

    pub(crate) fn receipt(&self) -> Check<Vec<u8>> {
        if self.receipt_exhausted {
            return Err("proof receipt exceeds the certificate storage limit".into());
        }
        Ok(self.encode())
    }

    pub(crate) fn require_replay(&mut self) {
        self.replay_only = true;
    }

    pub(crate) fn merge(&mut self, other: Self) -> Check<()> {
        for (key, certificate) in other.entries {
            if let std::collections::btree_map::Entry::Vacant(slot) = self.entries.entry(key) {
                let bytes = self.encoded_len + ENTRY_HEADER_BYTES + certificate.encoded_len();
                let steps = self.steps + certificate.step_count();
                slot.insert(certificate);
                self.encoded_len = bytes;
                self.steps = steps;
            }
        }
        Ok(())
    }

    pub(crate) fn use_portable_symbols(&mut self) {
        self.portable_symbols = true;
    }

    pub(crate) fn allow_portable_candidates(&mut self) {
        self.portable_candidates = true;
    }

    pub(crate) fn use_direct_assumptions(&mut self, enabled: bool) {
        self.direct_assumptions = enabled;
    }

    pub(crate) fn implies(
        &mut self,
        premises: &[Linear],
        goal: &Linear,
    ) -> Result<bool, Diagnostic> {
        self.check_implication(premises, goal, true)
    }

    /// A supporting inequality can be skipped when search or replay supplies
    /// no certificate. Required obligations still report their own errors.
    pub(crate) fn search_implication(
        &mut self,
        premises: &[Linear],
        goal: &Linear,
    ) -> Result<bool, Diagnostic> {
        match self.check_implication(premises, goal, false) {
            Err(error) if error.is_budget() => Ok(false),
            result => result,
        }
    }

    fn check_implication(
        &mut self,
        premises: &[Linear],
        goal: &Linear,
        required: bool,
    ) -> Result<bool, Diagnostic> {
        if self.direct_assumptions
            && (goal.terms.is_empty() && goal.constant >= 0
                || premises.iter().rev().any(|premise| {
                    premise.constant <= goal.constant && premise.terms == goal.terms
                }))
        {
            return Ok(true);
        }
        // Trivial goals and out-of-cache-domain obligations use the ordinary
        // checker, including its existing limits and early contradictions.
        if goal.terms.is_empty() && goal.constant >= 0 {
            return linear::implies_diagnostic(premises, goal);
        }
        let Some((rows, goal)) = linear::canonical(premises, goal) else {
            if self.replay_only {
                if !required {
                    return Ok(false);
                }
                return Err("affine obligation exceeds the replay cache domain".into());
            }
            return linear::implies_diagnostic(premises, goal);
        };
        let key = key(&rows, &goal, self.portable_symbols);
        let scoped = if let Some(work) = &mut self.work {
            let scoped = work.scoped_key(key);
            if let Some(candidate) = work.previous.remove(&scoped) {
                if linear::replay(&rows, &goal, &candidate).is_ok() {
                    work.checked.insert(
                        scoped,
                        CheckedWork {
                            obligation: key,
                            replayed: true,
                            scope: work.active,
                        },
                    );
                    work.counts[work.active].replayed += 1;
                    if !self.entries.contains_key(&key) {
                        self.insert(key, candidate);
                    }
                    return Ok(true);
                }
            } else if work.checked.contains_key(&scoped)
                && self
                    .entries
                    .get(&key)
                    .is_some_and(|candidate| linear::replay(&rows, &goal, candidate).is_ok())
            {
                return Ok(true);
            }
            Some(scoped)
        } else {
            None
        };
        if scoped.is_none()
            && let Some(candidate) = self.entries.get(&key)
        {
            if linear::replay(&rows, &goal, candidate).is_ok() {
                self.used.insert(key);
                return Ok(true);
            }
            self.remove(&key);
        }

        if let (Some(work), Some(scoped)) = (&mut self.work, scoped)
            && work.active == 0
            && let Some(certificate) = work.session.as_ref().and_then(|session| session.get(&key))
            && linear::replay(&rows, &goal, certificate).is_ok()
        {
            work.checked.insert(
                scoped,
                CheckedWork {
                    obligation: key,
                    replayed: false,
                    scope: 0,
                },
            );
            work.counts[0].replayed += 1;
            work.session_replayed += 1;
            if !self.entries.contains_key(&key) {
                let certificate = certificate.clone();
                self.insert(key, certificate);
            }
            return Ok(true);
        }

        if !self.portable_symbols && self.portable_candidates {
            let portable = self::key(&rows, &goal, true);
            if self
                .entries
                .get(&portable)
                .is_some_and(|certificate| linear::replay(&rows, &goal, certificate).is_ok())
            {
                self.used.insert(portable);
                return Ok(true);
            }
        }

        if self.replay_only {
            if !required {
                return Ok(false);
            }
            return Err(Diagnostic::new(
                Code::StaleEvidence,
                "no replayable certificate for affine obligation",
            ));
        }
        if let Some(work) = &mut self.work {
            work.counts[work.active].searched += 1;
        }
        let Some(certificate) = linear::derive_with_hint(&rows, &goal, premises.last())? else {
            return Ok(false);
        };
        linear::replay(&rows, &goal, &certificate)?;
        if let (Some(work), Some(scoped)) = (&mut self.work, scoped) {
            work.checked.insert(
                scoped,
                CheckedWork {
                    obligation: key,
                    replayed: false,
                    scope: work.active,
                },
            );
        }
        if !self.entries.contains_key(&key) {
            self.insert(key, certificate);
        }
        Ok(true)
    }

    fn remove(&mut self, key: &Key) {
        if let Some(certificate) = self.entries.remove(key) {
            self.encoded_len -= ENTRY_HEADER_BYTES + certificate.encoded_len();
            self.steps -= certificate.step_count();
            self.used.remove(key);
        }
    }

    fn insert(&mut self, key: Key, certificate: Certificate) {
        let added = ENTRY_HEADER_BYTES + certificate.encoded_len();
        self.steps += certificate.step_count();
        self.entries.insert(key, certificate);
        self.used.insert(key);
        self.encoded_len += added;
    }
}

pub(crate) fn key(premises: &[Linear], goal: &Linear, portable: bool) -> Key {
    let rows = premises.iter().chain(std::iter::once(goal));
    let mut symbols = BTreeMap::new();
    let mut bytes = if portable {
        // Private storage can change how many symbols have been allocated.
        // Compact only the symbols occurring in this obligation. This
        // preserves the order of the premise rows used by the certificate.
        let used: BTreeSet<_> = rows
            .clone()
            .flat_map(|row| row.terms.keys().copied())
            .collect();
        symbols.extend(
            used.into_iter()
                .enumerate()
                .map(|(index, symbol)| (symbol, index as u64)),
        );
        Vec::from(PORTABLE_DOMAIN)
    } else {
        Vec::from(OBLIGATION_DOMAIN)
    };
    bytes.extend_from_slice(&(premises.len() as u32).to_le_bytes());
    for row in rows {
        bytes.extend_from_slice(&row.constant.to_le_bytes());
        bytes.extend_from_slice(&(row.terms.len() as u16).to_le_bytes());
        for (&symbol, &coefficient) in &row.terms {
            let symbol = symbols.get(&symbol).copied().unwrap_or(symbol as u64);
            bytes.extend_from_slice(&symbol.to_le_bytes());
            bytes.extend_from_slice(&coefficient.to_le_bytes());
        }
    }
    *sha256(&bytes).as_bytes()
}

fn take<const N: usize>(bytes: &mut &[u8]) -> Check<[u8; N]> {
    let (front, rest) = bytes
        .split_first_chunk()
        .ok_or("truncated affine proof cache")?;
    *bytes = rest;
    Ok(*front)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obligation() -> Check<(Vec<Linear>, Linear)> {
        let x = Linear::symbol(0);
        Ok((
            vec![x.clone().sub(Linear::constant(2))?],
            x.sub(Linear::constant(1))?,
        ))
    }

    fn populate() -> Check<(Vec<Linear>, Linear, Vec<u8>)> {
        let (premises, goal) = obligation()?;
        let mut cache = Cache::default();
        assert!(cache.implies(&premises, &goal)?);
        Ok((premises, goal, cache.encode()))
    }

    fn combination(bytes: &[u8]) -> usize {
        let index = bytes.len() - 37;
        assert_eq!(bytes[index], 2);
        index
    }

    #[test]
    fn replays_an_imported_proof_for_canonical_premises() -> Check<()> {
        let (premises, goal, mut bytes) = populate()?;
        // A different but valid proof makes it observable whether the
        // importer replays the entry or replaces it with a fresh derivation.
        let combine = combination(&bytes);
        bytes[combine + 5..combine + 21].copy_from_slice(&2_i128.to_le_bytes());
        bytes[combine + 21..combine + 37].copy_from_slice(&2_i128.to_le_bytes());
        let mut cache = Cache::decode(&bytes)?;
        let scaled = premises[0].clone().scale(3)?;
        assert!(cache.implies(&[scaled, premises[0].clone()], &goal)?);
        assert_eq!(cache.used.len(), 1);
        assert_eq!(cache.encode(), bytes);
        Ok(())
    }

    #[test]
    fn rejects_invalid_weights_forward_edges_and_truncation() -> Check<()> {
        let (_, _, bytes) = populate()?;
        let combine = combination(&bytes);
        let mut negative = bytes.clone();
        negative[combine + 5..combine + 21].copy_from_slice(&(-1_i128).to_le_bytes());
        assert!(
            Cache::decode(&negative)
                .err()
                .unwrap()
                .contains("weights must be positive")
        );
        let mut forward = bytes.clone();
        forward[combine + 1..combine + 3].copy_from_slice(&2_u16.to_le_bytes());
        assert!(
            Cache::decode(&forward)
                .err()
                .unwrap()
                .contains("non-earlier row")
        );
        for length in [
            0,
            HEADER_BYTES - 1,
            HEADER_BYTES + ENTRY_HEADER_BYTES,
            bytes.len() - 1,
        ] {
            assert!(
                Cache::decode(&bytes[..length]).is_err(),
                "accepted length {length}"
            );
        }
        Ok(())
    }

    #[test]
    fn repairs_incorrect_positive_weights_by_deriving_again() -> Check<()> {
        let (premises, goal, bytes) = populate()?;
        let mut changed = bytes.clone();
        let combine = combination(&changed);
        changed[combine + 5..combine + 21].copy_from_slice(&2_i128.to_le_bytes());
        let mut cache = Cache::decode(&changed)?;
        assert!(cache.implies(&premises, &goal)?);
        assert_eq!(cache.encode(), bytes);
        Ok(())
    }

    #[test]
    fn stale_proof_under_a_rewritten_key_does_not_prove_a_false_obligation() -> Check<()> {
        let (_, goal, mut bytes) = populate()?;
        let weaker = vec![Linear::symbol(0)];
        let (rows, goal) = linear::canonical(&weaker, &goal).unwrap();
        bytes[HEADER_BYTES..HEADER_BYTES + 32].copy_from_slice(&key(&rows, &goal, false));
        let mut cache = Cache::decode(&bytes)?;
        assert!(!cache.implies(&weaker, &goal)?);
        assert_eq!(cache.encode(), Cache::default().encode());
        Ok(())
    }

    #[test]
    fn standalone_replay_checks_portable_candidates_against_current_rows() -> Check<()> {
        let (premises, goal, mut bytes) = populate()?;
        let (rows, normalized) = linear::canonical(&premises, &goal).unwrap();
        bytes[HEADER_BYTES..HEADER_BYTES + 32].copy_from_slice(&key(&rows, &normalized, true));
        let mut portable = Cache::decode(&bytes)?;
        portable.require_replay();
        portable.allow_portable_candidates();
        assert!(portable.implies(&premises, &goal)?);

        let weaker = vec![Linear::symbol(0)];
        let (rows, normalized) = linear::canonical(&weaker, &goal).unwrap();
        bytes[HEADER_BYTES..HEADER_BYTES + 32].copy_from_slice(&key(&rows, &normalized, true));
        let mut forged = Cache::decode(&bytes)?;
        forged.require_replay();
        forged.allow_portable_candidates();
        assert!(forged.implies(&weaker, &goal).is_err());
        Ok(())
    }

    #[test]
    fn skips_exhausted_supporting_search_without_waiving_required_checks() -> Check<()> {
        let mut premises: Vec<_> = (0..64)
            .map(|bound| Linear {
                constant: bound as i128,
                terms: (0..12)
                    .map(|symbol| {
                        let magnitude = ((bound + 1) * (2 * symbol + 1) + symbol * symbol) % 31 + 1;
                        let sign = if (bound + symbol) % 2 == 0 { 1 } else { -1 };
                        (symbol, sign * magnitude as i128)
                    })
                    .collect(),
            })
            .collect();
        let supported = Linear::symbol(0);
        premises.push(supported.clone());
        // The origin satisfies the premises and falsifies this bound. Searching
        // for it can still exhaust the elimination budget.
        let unsupported = supported.clone().sub(Linear::constant(1))?;
        let mut cache = Cache::default();
        assert!(
            cache
                .implies(&premises, &unsupported)
                .unwrap_err()
                .is_budget()
        );
        assert!(!cache.search_implication(&premises, &unsupported)?);
        assert!(cache.search_implication(&premises, &supported)?);
        let mut replay = Cache::decode(&cache.encode())?;
        replay.require_replay();
        assert!(!replay.search_implication(&premises, &unsupported)?);
        assert!(replay.implies(&premises, &supported)?);
        Ok(())
    }

    #[test]
    fn strictly_replays_a_wide_sparse_obligation() -> Check<()> {
        let premises: Vec<_> = (0..80).map(Linear::symbol).collect();
        let last = Linear::symbol(79);
        let mut cache = Cache::default();
        assert!(cache.implies(&premises, &last)?);
        let mut replay = Cache::decode(&cache.encode())?;
        replay.require_replay();
        assert!(replay.implies(&premises, &last)?);
        assert!(
            replay
                .implies(&premises, &last.sub(Linear::constant(1))?)
                .unwrap_err()
                .is_stale_evidence()
        );
        Ok(())
    }

    #[test]
    fn proof_work_checks_a_candidate_even_when_its_scoped_key_matches() -> Check<()> {
        let (premises, goal) = obligation()?;
        let scopes = vec![sha256(b"test scope")];
        let mut first = Cache::with_work(scopes.clone(), &[]);
        assert!(first.implies(&premises, &goal)?);
        let mut bytes = first.updated_work().unwrap();

        let weaker = [Linear::symbol(0)];
        let (rows, goal) = linear::canonical(&weaker, &goal).unwrap();
        let scoped = first
            .work
            .as_ref()
            .unwrap()
            .scoped_key(key(&rows, &goal, false));
        let key_start = WORK_MAGIC.len() + HEADER_BYTES;
        bytes[key_start..key_start + scoped.len()].copy_from_slice(&scoped);

        let mut next = Cache::with_work(scopes, &bytes);
        assert!(!next.implies(&weaker, &goal)?);
        let count = next.work_counts()[0];
        assert_eq!((count.replayed, count.searched), (0, 1));
        let repaired = next.updated_work().unwrap();
        assert!(
            Cache::decode(repaired.strip_prefix(WORK_MAGIC).unwrap())?
                .entries
                .is_empty()
        );
        Ok(())
    }

    #[test]
    fn proof_work_keeps_a_replayable_prefix_at_the_bundle_limit() -> Check<()> {
        let (premises, goal) = obligation()?;
        let retained = MAX_ENTRIES + 1;
        let total = retained + 1;
        let scopes: Vec<_> = (0..total)
            .map(|scope| sha256(&scope.to_le_bytes()))
            .collect();
        let check_scopes = |cache: &mut Cache| -> Check<()> {
            for scope in 0..total {
                cache.enter_scope(scope.checked_sub(1));
                assert!(cache.implies(&premises, &goal)?);
            }
            Ok(())
        };
        let mut first = Cache::with_work(scopes.clone(), &[]);
        check_scopes(&mut first)?;
        let entry_bytes = ENTRY_HEADER_BYTES + first.entries.values().next().unwrap().encoded_len();
        let limit = WORK_MAGIC.len()
            + BUNDLE_MAGIC.len()
            + 3 * size_of::<u64>()
            + 2 * HEADER_BYTES
            + retained * entry_bytes;

        let bounded = first.bounded_work(limit).unwrap();
        assert_eq!(bounded.len(), limit);
        let wire = bounded.strip_prefix(WORK_MAGIC).unwrap();
        assert!(wire.starts_with(BUNDLE_MAGIC));
        let snapshot = Cache::decode(wire)?;
        let checked = &first.work.as_ref().unwrap().checked;
        assert_eq!(checked.len(), total);
        assert!(snapshot.entries.keys().eq(checked.keys().take(retained)));

        let below = first.bounded_work(limit - 1).unwrap();
        let wire = below.strip_prefix(WORK_MAGIC).unwrap();
        assert!(wire.starts_with(MAGIC));
        assert_eq!(Cache::decode(wire)?.entries.len(), MAX_ENTRIES);

        let mut next = Cache::with_work(scopes, &bounded);
        check_scopes(&mut next)?;
        let replayed: usize = next.work_counts().iter().map(|count| count.replayed).sum();
        let searched: usize = next.work_counts().iter().map(|count| count.searched).sum();
        assert_eq!((replayed, searched), (retained, 1));
        assert!(next.bounded_work(limit).is_none());
        Ok(())
    }

    #[test]
    fn encodes_entries_in_key_order_and_bounds_imports() -> Check<()> {
        let (mut premises, goal) = obligation()?;
        premises.push(Linear::symbol(1));
        let other = Linear::symbol(0);
        let mut first = Cache::default();
        let mut second = Cache::default();
        for obligation in [&goal, &other] {
            assert!(first.implies(&premises, obligation)?);
        }
        premises.reverse();
        for obligation in [&other, &goal] {
            assert!(second.implies(&premises, obligation)?);
        }
        let bytes = first.encode();
        assert_eq!(bytes, second.encode());
        assert_eq!(Cache::decode(&bytes)?.encode(), bytes);

        let mut invalid_count = bytes.clone();
        invalid_count[MAGIC.len()..HEADER_BYTES].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(Cache::decode(&invalid_count).is_err());
        assert!(Cache::decode(&vec![0; MAX_CACHE_BYTES + 1]).is_err());
        Ok(())
    }

    #[test]
    fn bounds_decoded_steps_even_for_small_wire_entries() {
        let entries = 1024_u32;
        let steps = (MAX_TOTAL_STEPS / entries as usize + 1) as u32;
        let mut bytes = MAGIC.to_vec();
        bytes.extend_from_slice(&entries.to_le_bytes());
        for index in 0..entries {
            let mut key = [0; 32];
            key[..4].copy_from_slice(&index.to_be_bytes());
            bytes.extend_from_slice(&key);
            bytes.extend_from_slice(&(4 + steps).to_le_bytes());
            bytes.extend_from_slice(&steps.to_le_bytes());
            bytes.extend(std::iter::repeat_n(1, steps as usize));
        }
        assert!(bytes.len() < MAX_CACHE_BYTES);
        assert!(
            Cache::decode(&bytes)
                .err()
                .unwrap()
                .contains("total step limit")
        );
    }

    #[test]
    fn retains_all_obligations_across_bounded_wire_chunks() -> Check<()> {
        let (premises, goal) = obligation()?;
        let certificate = linear::derive(&premises, &goal)?.unwrap();
        let mut cache = Cache::default();
        let entries = 2 * MAX_ENTRIES + 1;
        for index in 0..entries {
            let mut key = [0_u8; 32];
            key[..8].copy_from_slice(&(index as u64).to_be_bytes());
            cache.insert(key, certificate.clone());
        }
        let receipt = cache.receipt()?;
        assert!(receipt.starts_with(BUNDLE_MAGIC));
        assert!(receipt.len() > MAX_CACHE_BYTES);
        assert_eq!(Cache::decode(&receipt)?.entries.len(), entries);
        assert_eq!(Cache::read_from(&receipt[..])?.encode(), receipt);
        let mut duplicate = receipt.clone();
        let first_chunk_len = u64::from_le_bytes(receipt[16..24].try_into().unwrap()) as usize;
        let second_chunk = 24 + first_chunk_len + 8;
        duplicate[second_chunk + HEADER_BYTES..second_chunk + HEADER_BYTES + 32]
            .copy_from_slice(&receipt[24 + HEADER_BYTES..24 + HEADER_BYTES + 32]);
        assert!(Cache::decode(&duplicate).is_err());
        assert!(Cache::read_from(&duplicate[..]).is_err());
        Ok(())
    }

    #[test]
    fn rejects_invalid_bundle_extents_and_trailers() -> Check<()> {
        let (_, _, chunk) = populate()?;
        let mut receipt = BUNDLE_MAGIC.to_vec();
        receipt.extend_from_slice(&1_u64.to_le_bytes());
        receipt.extend_from_slice(&(chunk.len() as u64).to_le_bytes());
        receipt.extend_from_slice(&chunk);
        assert_eq!(Cache::decode(&receipt)?.entries.len(), 1);
        assert_eq!(Cache::read_from(&receipt[..])?.entries.len(), 1);
        for length in [0, 7, 15, 23, receipt.len() - 1] {
            assert!(Cache::decode(&receipt[..length]).is_err());
            assert!(Cache::read_from(&receipt[..length]).is_err());
        }
        let mut excessive = receipt.clone();
        excessive[16..24].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(Cache::decode(&excessive).is_err());
        assert!(Cache::read_from(&excessive[..]).is_err());
        receipt.push(0);
        assert!(Cache::decode(&receipt).is_err());
        assert!(Cache::read_from(&receipt[..]).is_err());
        Ok(())
    }
}
