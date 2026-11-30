#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

#[path = "support/compiler_package.rs"]
mod compiler_package;

use std::{
    fs::{self, File},
    os::unix::process::ExitStatusExt,
    path::{Path, PathBuf},
    process::{Command, Output},
};

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[track_caller]
fn succeed(command: &mut Command) -> Vec<u8> {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?}: {output:?}");
    output.stdout
}

fn native_symbols(image: &Path, flags: &[&str]) -> String {
    String::from_utf8(succeed(Command::new("/usr/bin/nm").args(flags).arg(image))).unwrap()
}

const EXAMPLE: &str = r#"
function increment(value: UInt8) -> UInt8 { value + 1 }
function identity<Value>(value: Value) -> Value { value }
function unused() -> UInt8 { 42 }
function main() -> UInt8 effects { read_stdin, write_stdout } {
    let input = UInt8(read_byte())
    write_byte(increment(identity<UInt8>(input)))
    0
}
"#;

#[test]
fn bootstrap_build_retains_local_names_at_native_call_targets() {
    let root =
        Fixture(std::env::temp_dir().join(format!("truss-native-symbols-{}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    fs::write(
        root.0.join("package.truss"),
        "package \"native-symbols\" {}\n",
    )
    .unwrap();
    fs::write(root.0.join("main.truss"), EXAMPLE).unwrap();
    let image = root.0.join("program");
    let cli = |action| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_truss"));
        command
            .current_dir(&root.0)
            .env("PATH", "/nonexistent")
            .arg(action);
        command
    };
    succeed(&mut cli("lock"));
    succeed(cli("build").arg("-o").arg(&image));

    succeed(
        Command::new("/usr/bin/codesign")
            .args(["--verify", "--strict"])
            .arg(&image),
    );
    let symbols = native_symbols(&image, &["-m"]);
    let increment = symbols
        .lines()
        .find(|line| line.ends_with("_truss$increment"))
        .unwrap_or_else(|| panic!("{symbols}"));
    assert!(
        increment.contains("(__TEXT,__text) non-external"),
        "{increment}"
    );
    assert!(
        symbols.contains("non-external _truss$identity<UInt8>$"),
        "{symbols}"
    );
    assert!(symbols.contains("non-external _truss$unused"), "{symbols}");
    assert!(!native_symbols(&image, &["-g"]).contains("_truss$"));
    let disassembly = String::from_utf8(succeed(
        Command::new("/usr/bin/otool").arg("-tvV").arg(&image),
    ))
    .unwrap();
    assert!(
        disassembly.contains("_truss$increment:") && disassembly.contains("\tbl\t_truss$increment"),
        "{disassembly}"
    );
    let increment_code = disassembly.split_once("_truss$increment:\n").unwrap().1;
    assert!(
        increment_code
            .lines()
            .take_while(|line| !line.ends_with(':'))
            .any(|line| line.contains("\tbrk\t")),
        "{disassembly}"
    );

    let run = |input| -> Output {
        let stdin = root.0.join("stdin");
        fs::write(&stdin, [input]).unwrap();
        Command::new(&image)
            .stdin(File::open(stdin).unwrap())
            .output()
            .unwrap()
    };
    let status = run(b'@');
    assert!(status.status.success(), "{status:?}");
    assert_eq!(status.stdout, b"A");
    let trapped = run(255);
    assert_eq!(trapped.status.signal(), Some(5), "{trapped:?}"); // Darwin SIGTRAP
    assert!(trapped.stdout.is_empty());
}

#[test]
fn self_hosted_builds_emit_names_and_keep_legacy_caller_objects() {
    let fixture = Fixture(
        std::env::temp_dir().join(format!("truss-selfhosted-symbols-{}", std::process::id())),
    );
    fs::create_dir(&fixture.0).unwrap();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compiler_package = fixture.0.join("compiler");
    let compiler = fixture.0.join("c1");
    let cli = |compiler: &Path, root: &Path, action: &str| {
        let mut command = Command::new(compiler);
        command
            .current_dir(root)
            .env("PATH", "/nonexistent")
            .arg(action);
        command
    };
    compiler_package::copy_to(&compiler_package);
    succeed(&mut cli(bootstrap, &compiler_package, "lock"));
    succeed(
        cli(bootstrap, &compiler_package, "build")
            .arg("-o")
            .arg(&compiler),
    );

    let package = fixture.0.join("example");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"native-symbols\" {}\n",
    )
    .unwrap();
    fs::write(package.join("main.truss"), EXAMPLE).unwrap();
    succeed(&mut cli(&compiler, &package, "lock"));
    let image = fixture.0.join("program");
    succeed(cli(&compiler, &package, "build").arg("-o").arg(&image));
    succeed(
        Command::new("/usr/bin/codesign")
            .args(["--verify", "--strict"])
            .arg(&image),
    );
    let symbols = native_symbols(&image, &["-m"]);
    let increment = symbols
        .lines()
        .find(|line| line.ends_with("_truss$increment"))
        .unwrap_or_else(|| panic!("{symbols}"));
    assert!(
        increment.contains("(__TEXT,__text) non-external"),
        "{increment}"
    );
    assert!(
        symbols.contains("non-external _truss$identity$"),
        "{symbols}"
    );
    assert!(symbols.contains("non-external _truss$unused"), "{symbols}");
    assert!(!native_symbols(&image, &["-g"]).contains("_truss$"));

    let address =
        u64::from_str_radix(increment.split_ascii_whitespace().next().unwrap(), 16).unwrap();
    let offset = address - 0x1_0000_1000; // Canonical Mach-O __text base.
    let report = String::from_utf8(succeed(
        cli(bootstrap, &package, "verify")
            .arg("--image")
            .arg(&image)
            .args(["--function", "increment"]),
    ))
    .unwrap();
    assert!(
        report.contains(&format!(
            "verified linked ARM64 body of increment at __text+{offset:#x}.."
        )),
        "{report}"
    );
    let lookup = String::from_utf8(succeed(
        cli(bootstrap, &package, "symbolize")
            .arg("--image")
            .arg(&image)
            .args(["--text-offset", &offset.to_string()]),
    ))
    .unwrap();
    assert!(lookup.contains("\"name\":\"increment\""), "{lookup}");

    let input = package.join("stdin");
    fs::write(&input, b"@").unwrap();
    assert_eq!(
        succeed(Command::new(&image).stdin(File::open(input).unwrap())),
        b"A"
    );

    let caller = fixture.0.join("caller-object");
    succeed(
        cli(&compiler, &package, "caller-object")
            .arg("-o")
            .arg(&caller),
    );
    assert!(!native_symbols(&caller, &["-m"]).contains("_truss$"));
}
