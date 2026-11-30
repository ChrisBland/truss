use super::*;

const APPLICATION: &str = r#"
function available(value: A.State) -> Bool imports A = Alpha {
    match value { Ready => true, Busy => false }
}

function main() -> UInt8 imports A = Alpha, B = Beta {
    let first = A.Address { octet: 19 }
    let second: B.Address = B.Address { octet: 23 }
    if A.inspect(first) == 19 and B.inspect(second) == 23 and available(A.state()) {
        0
    } else { 1 }
}
"#;

#[test]
fn both_compilers_construct_only_public_records_from_the_selected_contract() {
    let fixture = Fixture::new();
    let c1 = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("qualified-records");
    let alpha = package.join("packages/test/alpha/1.0.0");
    let beta = package.join("packages/test/beta/1.0.0");
    let alpha_provider = package.join("packages/test/alpha-provider/1.0.0");
    let beta_provider = package.join("packages/test/beta-provider/1.0.0");
    for (directory, name) in [
        (&alpha, "alpha"),
        (&beta, "beta"),
        (&alpha_provider, "alpha-provider"),
        (&beta_provider, "beta-provider"),
    ] {
        fs::create_dir_all(directory).unwrap();
        fs::write(
            directory.join("package.truss"),
            format!("package \"test/{name}\" {{}}"),
        )
        .unwrap();
    }
    fs::write(
        package.join("package.truss"),
        r#"package "qualified-records" {
    requires Alpha from "test/alpha" version "1.0.0"
    bind Alpha to provider "test/alpha-provider" version "1.0.0"
    requires Beta from "test/beta" version "1.0.0"
    bind Beta to provider "test/beta-provider" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(
        alpha.join("module.truss"),
        r#"record Address { octet: UInt8 }
contract Alpha {
    opaque resource type Socket
    enum State { Ready, Busy }
    function inspect(address: Address) -> UInt8
    function state() -> State
    function close(socket: Socket) -> ()
}"#,
    )
    .unwrap();
    fs::write(
        beta.join("module.truss"),
        r#"record Address { octet: UInt8 }
contract Beta {
    enum State { Ready, Busy }
    function inspect(address: Address) -> UInt8
}"#,
    )
    .unwrap();
    fs::write(
        alpha_provider.join("module.truss"),
        r#"implementation InlineAlpha of Alpha {
    representation Socket { octet: UInt8 }
    private record Internal { octet: UInt8 }
    function inspect(address: Address) -> UInt8 { address.octet }
    function state() -> State { Ready }
    function close(socket: Socket) -> () { consume(socket); }
}"#,
    )
    .unwrap();
    fs::write(
        beta_provider.join("module.truss"),
        r#"implementation InlineBeta of Beta {
    function inspect(address: Address) -> UInt8 { address.octet }
}"#,
    )
    .unwrap();
    let source = package.join("main.truss");
    fs::write(&source, APPLICATION).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let invoke = |tool: &Path, action: &str| {
        Command::new(tool)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .output()
            .unwrap()
    };
    for tool in [c0, c1.as_path()] {
        succeed(invoke(tool, "run"));
    }

    for invalid in [
        APPLICATION.replace("A.inspect(first)", "A.inspect(second)"),
        APPLICATION.replace(
            "A.State) -> Bool imports A = Alpha",
            "B.State) -> Bool imports B = Beta",
        ),
        APPLICATION.replace("A.Address { octet: 19 }", "A.Internal { octet: 19 }"),
        APPLICATION.replace("A.Address { octet: 19 }", "Missing.Address { octet: 19 }"),
        APPLICATION.replace(
            "let first = A.Address",
            "let forged = A.Socket { octet: 19 }\n    A.close(forged)\n    let first = A.Address",
        ),
    ] {
        assert_ne!(invalid, APPLICATION);
        fs::write(&source, invalid).unwrap();
        for tool in [c0, c1.as_path()] {
            let rejected = invoke(tool, "check");
            assert!(!rejected.status.success(), "{tool:?}: {rejected:?}");
        }
    }
}
