use super::*;

const APPLICATION: &str = r#"
function main() -> UInt8 imports R = Reduction {
    if R.reduce(17) == 16 and R.reduce(0) == 0 and R.reduce(21) == 21 { 0 } else { 1 }
}
"#;
const PROVIDER: &str = r#"
implementation SmallReduction of Reduction {
    private record Step { next: UnsignedWord }

    function reduce(value: UnsignedWord) -> UnsignedWord {
        if value > 20 or value == 0 { return value }
        decrement(value).next
    }

    private function decrement(value: UnsignedWord) -> Step
        requires value >= 1 and value <= 20
        ensures result.next == value - 1
        terminates
    {
        let previous = identity<UnsignedWord>(value - 1)
        Step { next: previous }
    }

    private function identity<Number>(value: Number) -> Number
        ensures result == value
        terminates
    {
        value
    }
}
"#;

#[test]
fn both_compilers_check_private_provider_functions_without_exporting_them() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = fixture.0.join("private-provider");
    let contract = package.join("packages/test/reduction/1.0.0");
    let provider = package.join("packages/test/small-reduction/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "private-provider" {
    requires Reduction from "test/reduction" version "1.0.0"
    bind Reduction to provider "test/small-reduction" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"test/reduction\" {}",
    )
    .unwrap();
    fs::write(
        contract.join("module.truss"),
        r#"contract Reduction {
    function reduce(value: UnsignedWord) -> UnsignedWord
        ensures result <= value
        terminates
}"#,
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"test/small-reduction\" {}",
    )
    .unwrap();
    let implementation = provider.join("module.truss");
    let application = package.join("main.truss");
    fs::write(&implementation, PROVIDER).unwrap();
    fs::write(&application, APPLICATION).unwrap();

    let compile = |tool: &Path, action: &str, extra: &[&OsStr]| {
        Command::new(tool)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .args(extra)
            .output()
            .unwrap()
    };
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    succeed(compile(c0, "lock", &[]));
    for (index, tool) in [c0, &compiler].into_iter().enumerate() {
        let output = fixture.0.join(format!("private-helper-{index}"));
        succeed(compile(tool, "build", &["-o".as_ref(), output.as_os_str()]));
        succeed(Command::new(output).output().unwrap());
    }

    for source in [
        PROVIDER.replace("Step { next: previous }", "Step { next: value }"),
        PROVIDER.replace("    function reduce", "    private function reduce"),
        PROVIDER.replace("private function decrement", "function decrement"),
    ] {
        fs::write(&implementation, source).unwrap();
        succeed(compile(c0, "lock", &[]));
        for tool in [c0, &compiler] {
            assert!(!compile(tool, "check", &[]).status.success());
        }
    }

    fs::write(&implementation, PROVIDER).unwrap();
    fs::write(
        &application,
        APPLICATION.replace("R.reduce(17)", "R.decrement(17)"),
    )
    .unwrap();
    succeed(compile(c0, "lock", &[]));
    for tool in [c0, &compiler] {
        assert!(!compile(tool, "check", &[]).status.success());
    }
    fs::write(
        &application,
        r#"function main() -> UInt8 imports R = Reduction {
    let leaked: R.Step = R.reduce(17)
    0
}"#,
    )
    .unwrap();
    for tool in [c0, &compiler] {
        assert!(!compile(tool, "check", &[]).status.success());
    }
}
