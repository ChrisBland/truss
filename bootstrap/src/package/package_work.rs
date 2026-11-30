// Copyright Bret Taylor

//! Reuse immutable parser output within a single bootstrap process.

use std::collections::VecDeque;

use super::*;

const MAX_PACKAGES: usize = 64;
const MAX_SOURCE_BYTES: usize = 4 * 1024 * 1024;

#[derive(Clone, Copy, Default)]
pub(crate) struct PackageWorkCounts {
    pub(crate) parsed: usize,
    pub(crate) reused: usize,
}

#[derive(Default)]
pub(crate) struct PackageWork {
    packages: VecDeque<ParsedPackage>,
    source_bytes: usize,
    counts: PackageWorkCounts,
}

#[derive(PartialEq, Eq)]
pub(super) struct PackageIdentity {
    pub(super) manifest: Digest,
    pub(super) sources: Digest,
    pub(super) public_scope: Digest,
}

struct ParsedPackage {
    identity: PackageIdentity,
    prefix: String,
    source: Arc<Source>,
    bytes: usize,
}

impl PackageWork {
    pub(crate) fn counts(&self) -> PackageWorkCounts {
        self.counts
    }

    pub(super) fn scope(inputs: &Inputs) -> Digest {
        let public: BTreeSet<_> = inputs
            .bindings_in_graph()
            .map(|(_, binding)| &binding.requirement)
            .collect();
        let mut bytes = b"truss-c0-parsed-package-scope-v1\0".to_vec();
        key_field(&mut bytes, env!("TRUSS_BOOTSTRAP_FINGERPRINT"));
        key_field(&mut bytes, inputs.target.name());
        for coordinate in public {
            key_field(&mut bytes, &coordinate.0);
            key_field(&mut bytes, &coordinate.1);
            bytes.extend_from_slice(inputs.packages[coordinate].manifest_id.as_bytes());
            bytes.extend_from_slice(inputs.source_ids[coordinate].as_bytes());
        }
        sha256(&bytes)
    }

    pub(super) fn parse(
        &mut self,
        identity: PackageIdentity,
        sources: &Sources,
        prefix: &str,
    ) -> Result<Arc<Source>, String> {
        if let Some(index) = self
            .packages
            .iter()
            .position(|package| package.identity == identity && package.prefix == prefix)
        {
            let package = self.packages.remove(index).unwrap();
            let source = package.source.clone();
            self.packages.push_back(package);
            self.counts.reused += 1;
            return Ok(source);
        }

        self.counts.parsed += 1;
        let source = Arc::new(sources.parse(prefix)?);
        let bytes = sources
            .files
            .iter()
            .fold(0_usize, |bytes, file| bytes.saturating_add(file.text.len()));
        if bytes <= MAX_SOURCE_BYTES && self.packages.try_reserve(1).is_ok() {
            while self.packages.len() >= MAX_PACKAGES
                || self.source_bytes > MAX_SOURCE_BYTES - bytes
            {
                self.source_bytes -= self.packages.pop_front().unwrap().bytes;
            }
            self.source_bytes += bytes;
            self.packages.push_back(ParsedPackage {
                identity,
                prefix: prefix.to_owned(),
                source: source.clone(),
                bytes,
            });
        }
        Ok(source)
    }
}
