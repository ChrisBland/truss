use super::*;
use truss::digest::sha256;

const CONTRACT: &str = include_str!("../fixtures/relative-prefix/contract.truss");
const PROVIDER: &str = include_str!("../fixtures/relative-prefix/provider.truss");
const APPLICATION: &str = include_str!("../fixtures/relative-prefix/main.truss");

fn release(package: &Path, name: &str, source: &str) -> PathBuf {
    let directory = package.join("packages/local").join(name).join("1.0.0");
    fs::create_dir_all(&directory).unwrap();
    fs::write(
        directory.join("package.truss"),
        format!("package \"local/{name}\" {{}}\n"),
    )
    .unwrap();
    let module = directory.join("module.truss");
    fs::write(&module, source).unwrap();
    module
}

fn bind(package: &Path, provider: &str) {
    fs::write(
        package.join("package.truss"),
        format!(
            r#"package "chain-prefix" {{
    requires Chain from "local/chain-proof" version "1.0.0"
    bind Chain to provider "local/{provider}" version "1.0.0"
}}
"#
        ),
    )
    .unwrap();
}

fn change(base: &str, before: &str, after: &str) -> String {
    assert_eq!(base.matches(before).count(), 1, "{before}");
    base.replacen(before, after, 1)
}

#[test]
fn both_compilers_prove_descending_links_and_distinguish_view_origins() {
    let fixture = Fixture::new();
    let package = fixture.0.join("chain-prefix");
    let source = package.join("main.truss");
    release(&package, "chain-proof", CONTRACT);
    let selected = release(&package, "checked-chain", PROVIDER);
    let alternate = change(
        PROVIDER,
        "if slots[row].next > row { return row }",
        "let next = slots[row].next\n            if row < next { return row }",
    );
    release(&package, "alternate-chain", &alternate);
    fs::write(&source, APPLICATION).unwrap();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let stage_one = fixture.stage_one();
    let compilers = [c0, stage_one.as_path()];
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let exercise = |compiler| {
        succeed(run(compiler, &["lock"]));
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/chain-prefix"),
        )));
    };
    bind(&package, "checked-chain");
    for compiler in compilers {
        exercise(compiler);
    }
    let proof = fixture.0.join("chain.caller");
    succeed(provider_cli(
        &package,
        "prove-caller",
        &["-o".as_ref(), proof.as_os_str()],
    ));
    let bytes = fs::read(&proof).unwrap();
    assert!(bytes.starts_with(b"TRUSCP\x02\0"));
    let pin = sha256(&bytes).to_string();
    let replay = || {
        provider_cli(
            &package,
            "check-caller",
            &[
                "--caller-evidence".as_ref(),
                proof.as_os_str(),
                "--caller-pin".as_ref(),
                pin.as_ref(),
            ],
        )
    };
    bind(&package, "alternate-chain");
    for compiler in compilers {
        exercise(compiler);
        let output = succeed(replay());
        assert!(String::from_utf8_lossy(&output).contains(&format!("caller-sha256 {pin}")));
    }
    assert_eq!(fs::read(&proof).unwrap(), bytes);
    bind(&package, "checked-chain");

    let invalid_providers = [
        change(
            PROVIDER,
            "if slots[row].next > row { return row }",
            "if slots[row].next > occupied { return row }",
        ),
        change(
            PROVIDER,
            "if slots[bucket].head > occupied { return bucket }",
            "if slots[bucket].head > slots.len { return bucket }",
        ),
        change(
            PROVIDER,
            "        Success(slots)",
            "        Error(InvalidSlots { original: slots, index: 0, head: true })",
        ),
    ];
    for invalid in invalid_providers {
        fs::write(&selected, invalid).unwrap();
        succeed(run(c0, &["lock"]));
        for compiler in compilers {
            assert_rejected(&run(compiler, &["check"]), &["source verification"]);
            assert_proof_rejected(
                &run(compiler, &["check", "--replay-only"]),
                "source verification",
                true,
            );
        }
        assert_rejected(&replay(), &[]);
    }
    fs::write(&selected, PROVIDER).unwrap();
    succeed(run(c0, &["lock"]));

    let invalid_callers = [
        change(
            APPLICATION,
            "read_relative(&input[1..4], 1)",
            "read_relative(&input[2..4], 1)",
        ),
        change(
            APPLICATION,
            "slots[row].next <= row, index)",
            "slots[row].next <= row, occupied)",
        ),
        change(APPLICATION, "input[2] = 9", "input[0] = 9"),
    ];
    for invalid in invalid_callers {
        fs::write(&source, invalid).unwrap();
        for compiler in compilers {
            assert_rejected(
                &run(compiler, &["check"]),
                &[
                    "source verification",
                    "call precondition is not established",
                ],
            );
        }
        assert_rejected(&replay(), &[]);
    }
}
