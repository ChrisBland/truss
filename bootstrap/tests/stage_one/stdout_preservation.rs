use super::*;

const PROVIDER: &str = r#"
implementation Darwin of PreparedInput {
    external function host_read(fd: UInt32, output: &mutable Slice<UInt8>) -> UnsignedWord
        effects { host_io, write(output) } = "read";
    external function host_write(fd: UInt32, input: &Slice<UInt8>) -> UnsignedWord
        effects { host_io, read(input) } = "write";

    function prepare() -> UInt8 {
        let mutable input: [UInt8; 1] = [0; 1]
        host_read(0, &mutable input);
        0
    }
}
"#;

#[test]
fn both_compilers_check_stdout_preservation_of_bound_provider_bodies() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("preserved-output");
    let contract = package.join("packages/test/prepared-input/1.0.0");
    let provider = package.join("packages/test/reader/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"
package "preserved-output" {
    requires PreparedInput from "test/prepared-input" version "1.0.0"
    bind PreparedInput to provider "test/reader" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(package.join("main.truss"), r#"
function keep<T>(value: T) -> T effects { preserves_stdout } { value }

function main() -> UInt8 imports P = PreparedInput effects { host_io, read_stdin, write_stderr, preserves_stdout } {
    write_error_byte('!');
    keep<UInt8>(P.prepare())
}
"#).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/prepared-input\" {}",
    )
    .unwrap();
    fs::write(
        contract.join("module.truss"),
        r#"
contract PreparedInput {
    function prepare() -> UInt8 effects { host_io, read_stdin, preserves_stdout }
}
"#,
    )
    .unwrap();
    fs::write(provider.join("package.truss"), "package \"test/reader\" {}").unwrap();
    let body = provider.join("module.truss");

    let invoke = |compiler: &Path, operation: &str, options: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env_clear()
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg(operation)
                .args(options),
        )
    };
    for compiler in [bootstrap, stage_one.as_path()] {
        fs::write(&body, PROVIDER).unwrap();
        succeed(invoke(compiler, "lock", &[]));
        succeed(invoke(compiler, "build", &[]));
        succeed(invoke(compiler, "check", &["--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/preserved-output");
        let output = bounded_output(Command::new(image).stdin(std::process::Stdio::null()));
        assert!(output.status.success());
        assert!(output.stdout.is_empty());
        assert_eq!(output.stderr, b"!");

        if compiler == stage_one.as_path() {
            let object = package.join("caller.object");
            assert_rejected(
                &invoke(compiler, "caller-object", &["-o", object.to_str().unwrap()]),
                &["preserves_stdout"],
            );
            assert!(!object.exists());
        }

        for mutation in [
            PROVIDER.replace("host_read(0, &mutable input);", "host_write(1, &\"X\");"),
            PROVIDER.replace("host_read(0, &mutable input);", "read_byte();"),
        ] {
            fs::write(&body, mutation).unwrap();
            succeed(invoke(compiler, "lock", &[]));
            let rejected = invoke(compiler, "check", &[]);
            assert!(!rejected.status.success(), "{rejected:?}");
            assert!(
                String::from_utf8_lossy(&rejected.stderr).contains("preserves_stdout"),
                "{rejected:?}"
            );
        }
    }
}
