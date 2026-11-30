use super::*;

fn invoke(compiler: &Path, package: &Path, command: &str) -> Output {
    bounded_output(
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(package)
            .arg(command),
    )
}

fn package(fixture: &Fixture, name: &str, source: &str) -> PathBuf {
    let package = fixture.0.join(name);
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        format!("package \"{name}\" {{}}\n"),
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    package
}

#[test]
fn both_compilers_encode_large_frames_without_a_compiler_frame_ceiling() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    // Cross the former 2 MiB array-element and 4 MiB compiler frame limits.
    // This remains within the executable's declared 16 MiB main-thread stack.
    let package = package(
        &fixture,
        "large-frame",
        r#"
function inspect() -> UInt8 {
    let mutable bytes: [UInt8; 6291456] = [7; 6291456]
    bytes[0] = 3
    bytes[6291455] = 11
    if bytes[0] == 3 and bytes[3145728] == 7 and bytes[6291455] == 11 { 0 } else { 1 }
}
function main() -> UInt8 { inspect() }
"#,
    );
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        succeed(invoke(compiler, &package, "run"));
    }
}

#[test]
fn both_compilers_encode_more_than_65536_labels_and_the_old_code_workspace() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    // Two labels per conditional exceed the old 65,536-slot table. Both
    // branches perform checked-width work so this also exceeds the old
    // token, core-instruction, and 524,288-word native-code workspaces.
    let branches = 35_000;
    let mut source = String::from(
        "function exercise(enabled: Bool) -> UnsignedWord {\n\
         let mutable total: UnsignedWord = 0\n",
    );
    for _ in 0..branches {
        source.push_str(
            "if enabled { total = wrapping_add(total, UnsignedWord(1)) } \
             else { total = wrapping_add(total, UnsignedWord(2)) };\n",
        );
    }
    source.push_str("total\n}\n");
    source.push_str(&format!(
        "function main() -> UInt8 {{ if exercise(true) == {branches} and exercise(false) == {} {{ 0 }} else {{ 1 }} }}\n",
        2 * branches,
    ));
    let package = package(&fixture, "large-native-control-flow", &source);
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        succeed(invoke(compiler, &package, "run"));
    }
}
