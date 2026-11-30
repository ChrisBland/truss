use super::*;

#[test]
fn both_compilers_reject_retired_provider_imports() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let package = fixture.0.join("retired-import");
    let contract = package.join("packages/test/runtime/1.0.0");
    let provider = package.join("packages/test/runtime/darwin/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "retired-import" {
    requires Runtime from "test/runtime" version "1.0.0"
    bind Runtime to provider "test/runtime/darwin" version "1.0.0"
}"#,
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        "function main() -> UInt8 imports Host = Runtime effects { host_io } { Host.probe() }\n",
    )
    .unwrap();
    fs::write(
        contract.join("package.truss"),
        r#"package "test/runtime" {}"#,
    )
    .unwrap();
    fs::write(
        contract.join("contract.truss"),
        "contract Runtime { function probe() -> UInt8 effects { host_io } }\n",
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        r#"package "test/runtime/darwin" {}"#,
    )
    .unwrap();
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for (binding, signature, call) in [
        (
            "curl_easy_init",
            "() -> UInt64",
            "if retired() == 0 { return 1 };",
        ),
        (
            "openssl_version_num",
            "() -> UInt64",
            "if retired() == 0 { return 1 };",
        ),
        ("truss_tls13_close", "(handle: UInt64) -> ()", "retired(0);"),
    ] {
        fs::write(
            provider.join("provider.truss"),
            format!(
                r#"implementation Darwin of Runtime {{
    external function retired{signature} effects {{ host_io }} = "{binding}";
    function probe() -> UInt8 {{ {call} 0 }}
}}
"#
            ),
        )
        .unwrap();
        succeed(run(bootstrap, &["lock", "--offline"]));
        assert_rejected(
            &run(bootstrap, &["build", "--offline", "--locked"]),
            &[&format!("unsupported external function {binding}")],
        );
        assert_rejected(
            &run(&self_hosted, &["build", "--offline", "--locked"]),
            &["invalid external function declaration or unaudited host binding"],
        );
        assert!(
            !package
                .join("build/aarch64-apple-darwin/retired-import")
                .exists()
        );
    }
}
