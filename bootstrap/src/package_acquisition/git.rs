// Copyright Bret Taylor

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};

use super::{check_object, check_subdir};

pub(super) type Tags = BTreeMap<String, String>;

pub(super) fn tags(repository: &str) -> Result<Tags, String> {
    let output = git(None, ["ls-remote", "--tags", "--", repository])?;
    let text = std::str::from_utf8(&output).map_err(|_| "Git returned non-UTF-8 tags")?;
    let mut tags = Tags::new();
    let mut peeled = Tags::new();
    for line in text.lines() {
        let (object, name) = line.split_once('\t').ok_or("invalid Git tag response")?;
        let name = name
            .strip_prefix("refs/tags/")
            .ok_or("invalid Git tag response")?;
        check_object(object)?;
        if let Some(name) = name.strip_suffix("^{}") {
            peeled.insert(name.to_owned(), object.to_owned());
        } else {
            tags.insert(name.to_owned(), object.to_owned());
        }
    }
    for (name, commit) in peeled {
        if let Some(entry) = tags.get_mut(&name) {
            *entry = commit;
        }
    }
    Ok(tags)
}

pub(super) fn checkout_commit(directory: &Path, commit: &str) -> Result<bool, String> {
    let revision = format!("{commit}^{{commit}}");
    let output = command(
        Some(directory),
        ["rev-parse", "--verify", "--quiet", &revision],
    )?;
    Ok(output.status.success()
        && std::str::from_utf8(&output.stdout).is_ok_and(|text| text.trim_end() == commit))
}

pub(super) fn init(repository: &Path, alternate_hash: bool) -> Result<(), String> {
    let format = if alternate_hash { "sha256" } else { "sha1" };
    git(
        None,
        [
            OsStr::new("init"),
            OsStr::new("--bare"),
            OsStr::new("--quiet"),
            OsStr::new("--object-format"),
            OsStr::new(format),
            repository.as_os_str(),
        ],
    )?;
    Ok(())
}

pub(super) fn fetch(
    directory: &Path,
    repository: &str,
    commit: &str,
    tag: Option<&str>,
) -> Result<(), String> {
    static NEXT_FETCH: AtomicU64 = AtomicU64::new(0);
    let serial = NEXT_FETCH.fetch_add(1, Ordering::Relaxed);
    let incoming = format!("refs/truss-fetch/{}/{serial}", std::process::id());
    let acquisition = tag.map(|tag| format!("refs/tags/{tag}"));
    let requested = acquisition.as_deref().unwrap_or(commit);
    let refspec = format!("{requested}:{incoming}");
    git(
        Some(directory),
        [
            "fetch",
            "--quiet",
            "--no-tags",
            "--no-write-fetch-head",
            "--",
            repository,
            &refspec,
        ],
    )?;
    let incoming_commit = format!("{incoming}^{{commit}}");
    let fetched = git(Some(directory), ["rev-parse", "--verify", &incoming_commit])?;
    if std::str::from_utf8(&fetched).ok().map(str::trim_end) != Some(commit) {
        let _ = git(Some(directory), ["update-ref", "-d", &incoming]);
        return Err(format!(
            "Git source changed while fetching expected commit {commit}"
        ));
    }
    let keep = format!("refs/truss/{commit}");
    git(Some(directory), ["update-ref", &keep, commit])?;
    git(Some(directory), ["update-ref", "-d", &incoming])?;
    Ok(())
}

pub(super) fn extract(
    repository: &Path,
    commit: &str,
    subdir: &str,
    output: &Path,
) -> Result<(), String> {
    let tree = if subdir == "." {
        commit.to_owned()
    } else {
        format!("{commit}:{subdir}")
    };
    let data = git(
        Some(repository),
        ["ls-tree", "--full-tree", "-r", "-z", &tree],
    )?;
    let text =
        std::str::from_utf8(&data).map_err(|_| "package tree contains a non-UTF-8 file path")?;
    let files = text
        .split_terminator('\0')
        .map(|line| {
            let (object, path) = line.split_once('\t').ok_or("invalid Git tree entry")?;
            check_subdir(path, false)?;
            let parts: Vec<_> = object.split_ascii_whitespace().collect();
            let [mode, kind, hash] = parts.as_slice() else {
                return Err("invalid Git tree object".into());
            };
            check_object(hash)?;
            Ok((*mode, *kind, *hash, path))
        })
        .collect::<Result<Vec<_>, String>>()?;

    let manifest_blob = files
        .iter()
        .find(|(_, _, _, path)| *path == "package.truss")
        .filter(|(mode, kind, _, _)| *kind == "blob" && matches!(*mode, "100644" | "100755"))
        .ok_or_else(|| format!("{commit}:{subdir}: expected a regular package.truss"))?;
    let contents = git(Some(repository), ["cat-file", "blob", manifest_blob.2])?;
    let manifest = std::str::from_utf8(&contents).map_err(|_| "package.truss is not UTF-8")?;
    let package = crate::parser::parse_package(manifest)?;
    let variants: BTreeSet<_> = package
        .variants
        .iter()
        .map(|variant| variant.path.as_str())
        .collect();
    let nested: BTreeSet<_> = files
        .iter()
        .filter_map(|(_, _, _, file)| file.strip_suffix("/package.truss"))
        .filter(|path| !variants.contains(path))
        .collect();
    let mut manifest = false;
    let mut materialized = BTreeSet::new();
    for (mode, kind, hash, path) in files.iter().copied() {
        if !package_file(path, &nested) {
            continue;
        }
        if kind != "blob" || !matches!(mode, "100644" | "100755") {
            return Err(format!(
                "package entry {path} must be a regular tracked file"
            ));
        }
        let bytes = if path == "package.truss" {
            contents.clone()
        } else {
            git(Some(repository), ["cat-file", "blob", hash])?
        };
        let destination = output.join(path);
        let parent = destination.parent().expect("package file has a parent");
        fs::create_dir_all(parent)
            .and_then(|()| {
                fs::OpenOptions::new()
                    .create_new(true)
                    .write(true)
                    .open(&destination)?
                    .write_all(&bytes)
            })
            .map_err(|error| format!("{}: {error}", destination.display()))?;
        materialized.insert(PathBuf::from(path));
        manifest |= path == "package.truss";
    }
    if !manifest {
        return Err(format!("{commit}:{subdir}: missing package.truss"));
    }
    if materialized != extracted_paths(output)? {
        return Err(format!(
            "{commit}:{subdir}: package filenames change in the local filesystem"
        ));
    }
    Ok(())
}

fn extracted_paths(root: &Path) -> Result<BTreeSet<PathBuf>, String> {
    let mut files = BTreeSet::new();
    let mut directories = vec![root.to_owned()];
    while let Some(directory) = directories.pop() {
        for entry in
            fs::read_dir(&directory).map_err(|error| format!("{}: {error}", directory.display()))?
        {
            let entry = entry.map_err(|error| format!("{}: {error}", directory.display()))?;
            let path = entry.path();
            let kind = entry
                .file_type()
                .map_err(|error| format!("{}: {error}", path.display()))?;
            if kind.is_dir() {
                directories.push(path);
            } else {
                files.insert(
                    path.strip_prefix(root)
                        .expect("relative extracted path")
                        .to_owned(),
                );
            }
        }
    }
    Ok(files)
}

fn package_file(path: &str, nested: &BTreeSet<&str>) -> bool {
    let first = path.split('/').next().expect("nonempty package path");
    if matches!(first, "build" | "packages") || path.split('/').any(|name| name.starts_with('.')) {
        return false;
    }
    let mut parent = path;
    while let Some((directory, _)) = parent.rsplit_once('/') {
        if nested.contains(directory) {
            return false;
        }
        parent = directory;
    }
    true
}

fn git<I, S>(directory: Option<&Path>, arguments: I) -> Result<Vec<u8>, String>
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let output = command(directory, arguments)?;
    if output.status.success() {
        Ok(output.stdout)
    } else {
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        if diagnostic.trim().is_empty() {
            Err(format!("Git exited with {}", output.status))
        } else {
            Err(format!("Git: {}", diagnostic.trim_end()))
        }
    }
}

fn command<I, S>(directory: Option<&Path>, arguments: I) -> Result<Output, String>
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let mut command = Command::new("git");
    command.args([
        "-c",
        "core.hooksPath=/dev/null",
        "-c",
        "protocol.ext.allow=never",
        "-c",
        "gc.auto=0",
    ]);
    if let Some(directory) = directory {
        command.arg("-C").arg(directory);
    }
    for variable in [
        "GIT_DIR",
        "GIT_COMMON_DIR",
        "GIT_WORK_TREE",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_NAMESPACE",
    ] {
        command.env_remove(variable);
    }
    command.env("GIT_NO_REPLACE_OBJECTS", "1");
    command
        .args(arguments)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("could not run git: {error}"))
}
