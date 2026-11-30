// Copyright Bret Taylor

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};

use super::{Coordinate, read_manifest, valid_component};

const WORKSPACE_VERSION: &str = "~workspace";
pub(super) const SOURCE_MAP: &str = "truss.workspace";

#[derive(Default)]
pub(super) struct Workspace {
    root: Option<PathBuf>,
    sources: BTreeMap<Coordinate, PathBuf>,
    selected: BTreeSet<Coordinate>,
    overrides: BTreeSet<Coordinate>,
}

impl Workspace {
    pub(super) fn open(root: &Path, overrides: &[(Coordinate, PathBuf)]) -> Result<Self, String> {
        let mut result = Self::default();
        for directory in root.ancestors() {
            let source_map = directory.join(SOURCE_MAP);
            match fs::symlink_metadata(&source_map) {
                Ok(metadata) if metadata.is_file() => {}
                Ok(_) => {
                    return Err(format!(
                        "{}: expected a regular workspace file",
                        source_map.display()
                    ));
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => continue,
                Err(error) => return Err(format!("{}: {error}", source_map.display())),
            }
            let text = fs::read_to_string(&source_map)
                .map_err(|error| format!("{}: {error}", source_map.display()))?;
            result.root = Some(directory.to_owned());
            for line in text.lines().map(str::trim) {
                if line.is_empty() || line.starts_with('#') {
                    continue;
                }
                let mut fields = line.split_ascii_whitespace();
                let (Some("package"), Some(id), Some(version)) =
                    (fields.next(), fields.next(), fields.next())
                else {
                    return Err(format!(
                        "{}: invalid workspace entry: {line}",
                        source_map.display()
                    ));
                };
                let path = match (fields.next(), fields.next()) {
                    (Some(path), None) => Some(PathBuf::from(path)),
                    (None, None) => id
                        .strip_prefix("truss/")
                        .filter(|suffix| suffix.contains('/'))
                        .map(|suffix| Path::new("library").join(suffix)),
                    _ => None,
                };
                let Some(path) = path.filter(|path| normalize(path).is_some()) else {
                    return Err(format!(
                        "{}: invalid workspace entry: {line}",
                        source_map.display()
                    ));
                };
                let coordinate = (id.to_owned(), version.to_owned());
                if !valid_coordinate(&coordinate) {
                    return Err(format!(
                        "{}: invalid workspace entry: {line}",
                        source_map.display()
                    ));
                }
                if result
                    .sources
                    .insert(coordinate, directory.join(path))
                    .is_some()
                {
                    return Err(format!(
                        "{}: duplicate workspace coordinate {id}@{version}",
                        source_map.display()
                    ));
                }
            }
            break;
        }
        for (coordinate, path) in overrides {
            if !valid_coordinate(coordinate) || path.as_os_str().is_empty() {
                return Err(format!(
                    "invalid override {}@{}",
                    coordinate.0, coordinate.1
                ));
            }
            if !result.overrides.insert(coordinate.clone()) {
                return Err(format!(
                    "duplicate override {}@{}",
                    coordinate.0, coordinate.1
                ));
            }
            result.sources.insert(coordinate.clone(), root.join(path));
        }
        Ok(result)
    }

    pub(super) fn source(&mut self, coordinate: &Coordinate) -> Result<Option<PathBuf>, String> {
        let Some(path) = self.sources.get(coordinate) else {
            return Ok(None);
        };
        let resolved = match &self.root {
            Some(root) if !self.overrides.contains(coordinate) => workspace_path(root, path)?,
            _ => fs::canonicalize(path).map_err(|error| format!("{}: {error}", path.display()))?,
        };
        reject_private_variant(&resolved)?;
        self.selected.insert(coordinate.clone());
        Ok(Some(resolved))
    }

    pub(super) fn source_map(self) -> BTreeMap<Coordinate, PathBuf> {
        self.sources
    }

    pub(super) fn direct(&mut self, declaring: &Path, value: &str) -> Result<Coordinate, String> {
        let root = self
            .root
            .as_ref()
            .ok_or("path dependencies require a truss.workspace")?;
        if !declaring.starts_with(root) || value.is_empty() || Path::new(value).is_absolute() {
            return Err(format!(
                "{}: expected a relative workspace package path",
                declaring.display()
            ));
        }
        let path = workspace_path(root, &declaring.join(value))?;
        reject_private_variant(&path)?;
        let (manifest, _) = read_manifest(&path.join("package.truss"))?;
        let coordinate = (manifest.name, WORKSPACE_VERSION.to_owned());
        if !coordinate
            .0
            .split('/')
            .all(|part| valid_component(part, false))
        {
            return Err(format!(
                "{}: invalid workspace package name",
                path.display()
            ));
        }
        match self.sources.entry(coordinate.clone()) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(path);
            }
            std::collections::btree_map::Entry::Occupied(entry) if *entry.get() == path => {}
            std::collections::btree_map::Entry::Occupied(_) => {
                return Err(format!(
                    "workspace package {} appears in more than one directory",
                    coordinate.0
                ));
            }
        }
        Ok(coordinate)
    }

    pub(super) fn finish(self) -> Result<BTreeSet<Coordinate>, String> {
        if let Some((id, version)) = self.overrides.difference(&self.selected).next() {
            return Err(format!(
                "override {id}@{version} is outside the selected package graph"
            ));
        }
        Ok(self.selected)
    }
}

fn reject_private_variant(path: &Path) -> Result<(), String> {
    if let (Some(parent), Some(name)) = (path.parent(), path.file_name()) {
        let manifest = parent.join("package.truss");
        if manifest.is_file() {
            let (package, _) = read_manifest(&manifest)?;
            if package
                .variants
                .iter()
                .any(|variant| name == variant.path.as_str())
            {
                return Err(format!(
                    "{}: bind the public package containing this private variant",
                    path.display()
                ));
            }
        }
    }
    Ok(())
}

fn workspace_path(root: &Path, candidate: &Path) -> Result<PathBuf, String> {
    let normalized = candidate
        .strip_prefix(root)
        .ok()
        .and_then(normalize)
        .map(|relative| root.join(relative));
    let resolved =
        fs::canonicalize(candidate).map_err(|error| format!("{}: {error}", candidate.display()))?;
    if normalized.as_deref() != Some(resolved.as_path()) {
        return Err(format!(
            "{}: path escapes the workspace or contains a symbolic link",
            candidate.display()
        ));
    }
    Ok(resolved)
}

fn normalize(path: &Path) -> Option<PathBuf> {
    let mut normalized = PathBuf::new();
    for component in path.components() {
        match component {
            Component::Normal(name) => normalized.push(name),
            Component::CurDir => {}
            Component::ParentDir if normalized.pop() => {}
            _ => return None,
        }
    }
    Some(normalized)
}

fn valid_coordinate(coordinate: &Coordinate) -> bool {
    coordinate
        .0
        .split('/')
        .all(|part| valid_component(part, false))
        && valid_component(&coordinate.1, true)
}
