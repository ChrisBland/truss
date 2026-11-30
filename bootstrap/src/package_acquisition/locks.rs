// Copyright Bret Taylor

use std::{collections::BTreeMap, fmt::Write as _};

use truss::digest::{Digest, sha256};

use crate::{package::Coordinate, target::Target};

use super::{
    ReleasePin, SnapshotPins, check_coordinate, check_object, check_repository, check_subdir,
    standard_subdir,
};

const SOURCE_LOCK_HEADER: &str = "truss-package-sources-lock-v1";

type PackageEdges = BTreeMap<Coordinate, SnapshotPins>;

pub(super) struct CompilerLock {
    pub(super) target: Target,
    pub(super) root: String,
    pub(super) manifest: Digest,
    pub(super) dependencies: PackageEdges,
    pub(super) providers: Vec<ProviderBinding>,
}

pub(super) struct ProviderBinding {
    pub(super) contract: String,
    pub(super) requirement: Coordinate,
    pub(super) provider: Coordinate,
}

pub(super) fn compiler_lock(input: &str) -> Result<CompilerLock, String> {
    compiler_lock_for_target(input, Target::DarwinArm64)
}

pub(super) fn compiler_lock_for_target(
    input: &str,
    target: Target,
) -> Result<CompilerLock, String> {
    let mut lines = input.lines();
    if lines.next() != Some("truss-bootstrap-lock-v2")
        || lines.next().and_then(|line| line.strip_prefix("target ")) != Some(target.name())
    {
        return Err(format!(
            "expected a compatible package lock for {}",
            target.name()
        ));
    }
    let root_fields = lines
        .next()
        .map(|line| line.split_ascii_whitespace().collect::<Vec<_>>());
    let Some(["package", root, manifest]) = root_fields.as_deref() else {
        return Err("invalid package.lock root package".into());
    };
    let root = (*root).to_owned();
    let manifest = parse_digest(manifest)?;
    let mut dependencies = PackageEdges::new();
    let mut bindings = BTreeMap::<_, (Option<Coordinate>, Option<Coordinate>)>::new();
    for line in lines {
        let words = line.split_ascii_whitespace().collect::<Vec<_>>();
        let (owner, fields) = match words.as_slice() {
            ["dependency", owner, release, rest @ ..] => {
                check_coordinate(owner, release)?;
                (Some((*owner, *release)), rest)
            }
            fields => (None, fields),
        };
        match fields {
            [
                role @ ("contract" | "provider" | "implemented-contract"),
                contract,
                id,
                version,
                manifest,
                source,
            ] => {
                let package = coordinate(id, version)?;
                if *role != "implemented-contract" {
                    let binding = bindings.entry((owner, *contract)).or_default();
                    let slot = if *role == "contract" {
                        &mut binding.0
                    } else {
                        &mut binding.1
                    };
                    if slot.replace(package.clone()).is_some() {
                        return Err(format!("duplicate {role} edge for {contract}"));
                    }
                }
                let pin = SnapshotPins {
                    manifest: parse_digest(manifest)?,
                    source: parse_digest(source)?,
                    proof: None,
                };
                if let Some(prior) = dependencies.insert(package, pin)
                    && prior != pin
                {
                    return Err(format!(
                        "conflicting package.lock inputs for {id}@{version}"
                    ));
                }
            }
            ["proof", id, version, digest] => {
                let pin = dependencies
                    .get_mut(&coordinate(id, version)?)
                    .ok_or_else(|| format!("unselected package.lock proof for {id}@{version}"))?;
                if pin.proof.replace(parse_digest(digest)?).is_some() {
                    return Err(format!("duplicate package.lock proof for {id}@{version}"));
                }
            }
            _ => return Err(format!("invalid package.lock entry {line:?}")),
        }
    }
    let providers = bindings
        .into_iter()
        .map(
            |((_, contract), (requirement, provider))| match (requirement, provider) {
                (Some(requirement), Some(provider)) => Ok(ProviderBinding {
                    contract: contract.to_owned(),
                    requirement,
                    provider,
                }),
                _ => Err(format!("incomplete package.lock binding for {contract}")),
            },
        )
        .collect::<Result<Vec<_>, String>>()?;
    Ok(CompilerLock {
        target,
        root,
        manifest,
        dependencies,
        providers,
    })
}

pub(super) fn decode(
    input: &str,
    semantic_lock: &str,
    compiler: &CompilerLock,
) -> Result<BTreeMap<Coordinate, ReleasePin>, String> {
    let mut lines = input.lines();
    if lines.next() != Some(SOURCE_LOCK_HEADER) {
        return Err("unknown package.sources.lock format".into());
    }
    let expected = format!("lock {}", sha256(semantic_lock.as_bytes()));
    if lines.next() != Some(expected.as_str()) {
        return Err(
            "package.sources.lock and package.lock disagree. Restore the matching lockfiles from an approved revision before resolving packages.".into(),
        );
    }
    let mut pins = BTreeMap::new();
    for line in lines {
        // Tabs let local mirror paths contain spaces without escaping.
        let fields: Vec<_> = line.split('\t').collect();
        let [id, version, repository, subdir, commit] = fields.as_slice() else {
            return Err("invalid package.sources.lock entry".into());
        };
        let coordinate = coordinate(id, version)?;
        check_repository(repository)?;
        check_subdir(subdir, true)?;
        check_object(commit)?;
        if let Some(expected) = standard_subdir(id)
            && *subdir != expected
        {
            return Err(format!(
                "{id}@{version}: first-party release must use {expected}"
            ));
        }
        let inputs = *compiler.dependencies.get(&coordinate).ok_or_else(|| {
            format!("package.sources.lock selects unlocked package {id}@{version}")
        })?;
        if inputs.proof.is_none() {
            return Err(format!(
                "{id}@{version}: Git release has no locked package.proof"
            ));
        }
        let entry = ReleasePin {
            repository: (*repository).to_owned(),
            subdir: (*subdir).to_owned(),
            commit: (*commit).to_owned(),
            target: compiler.target,
            inputs,
        };
        if pins.insert(coordinate, entry).is_some() {
            return Err(format!(
                "duplicate package.sources.lock entry for {id}@{version}"
            ));
        }
    }
    Ok(pins)
}

pub(super) fn encode(lock: &str, pins: &BTreeMap<Coordinate, ReleasePin>) -> String {
    let mut output = format!("{SOURCE_LOCK_HEADER}\nlock {}\n", sha256(lock.as_bytes()));
    for ((id, version), pin) in pins {
        writeln!(
            output,
            "{id}\t{version}\t{}\t{}\t{}",
            pin.repository, pin.subdir, pin.commit
        )
        .expect("writing into a string cannot fail");
    }
    output
}

fn coordinate(id: &str, version: &str) -> Result<Coordinate, String> {
    check_coordinate(id, version)?;
    Ok((id.to_owned(), version.to_owned()))
}

fn parse_digest(text: &str) -> Result<Digest, String> {
    let mut output = [0; 32];
    if text.len() != 64
        || !text
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err("invalid package.lock digest".into());
    }
    for (byte, index) in output.iter_mut().zip((0..64).step_by(2)) {
        *byte = u8::from_str_radix(&text[index..index + 2], 16).expect("validated hex digest");
    }
    Ok(Digest::from_bytes(output))
}
