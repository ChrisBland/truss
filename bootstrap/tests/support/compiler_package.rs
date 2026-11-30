use std::{fs, path::Path, process::Command};

#[allow(dead_code)]
pub fn copy_to(destination: &Path) {
    copy_sources(destination);
    copy_dependencies(destination);
}

pub fn copy_sources(destination: &Path) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../compiler");
    fs::create_dir_all(destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        let source = entry.path();
        if entry.file_type().unwrap().is_file()
            && source.extension().is_some_and(|ext| ext == "truss")
        {
            fs::copy(&source, destination.join(entry.file_name())).unwrap();
        }
    }
}

pub fn copy_dependencies(destination: &Path) {
    copy_dependencies_for_target(destination, "aarch64-apple-darwin");
}

pub fn copy_dependencies_for_target(destination: &Path, target: &str) {
    let compiler = option_env!("CARGO_BIN_EXE_truss")
        .expect("compiler package integration tests require the bootstrap executable");
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let output = Command::new(compiler)
        .env("TRUSS_LIBRARY_ROOT", checkout)
        .args(["fetch", "--offline", "--target", target])
        .arg(destination)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "could not prepare {}: {}",
        destination.display(),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[allow(dead_code)]
pub fn copy_published_package(source: &Path, destination: &Path, variant: Option<&str>) {
    fs::create_dir_all(destination).unwrap();
    if let Some(variant) = variant {
        fs::copy(
            source.join("package.truss"),
            destination.join("package.truss"),
        )
        .unwrap();
        copy_published_sources(&source.join(variant), &destination.join(variant));
    } else {
        copy_published_sources(source, destination);
    }
    let lock = source.join("package.lock");
    if lock.is_file() {
        fs::copy(lock, destination.join("package.lock")).unwrap();
    }
}

fn copy_published_sources(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_file()
            && (entry.path().extension().is_some_and(|ext| ext == "truss")
                || entry.file_name() == "package.proof")
        {
            fs::copy(entry.path(), destination.join(entry.file_name())).unwrap();
        }
    }
}
