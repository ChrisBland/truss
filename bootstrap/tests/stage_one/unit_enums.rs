use super::*;

const ENUMS: &str = r#"
enum Phase { Queued, Active, Done }
enum Other { OtherActive }
enum Payload { Empty, Full(UInt8) }
record State { phase: Phase }

function active(value: Bool) -> Bool
    ensures result == value
    terminates
{
    let state = State { phase: if value { Active } else { Queued } }
    state.phase == Active
}

function main() -> UInt8 {
    let state = State { phase: Done }
    if active(true) and active(false) == false and state.phase != Active { 0 } else { 1 }
}
"#;

#[test]
fn both_compilers_compare_payload_free_enums_by_nominal_type() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("unit-enums");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"unit-enums\" {}\n").unwrap();
    let source = package.join("main.truss");
    fs::write(&source, ENUMS).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for (stage, compiler) in [
        ("c0", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("c1", stage_one.as_path()),
    ] {
        let run = |action: &str, args: &[&OsStr]| {
            Command::new(compiler)
                .current_dir(&package)
                .arg(action)
                .args(args)
                .output()
                .unwrap()
        };
        let image = fixture.0.join(stage);
        fs::write(&source, ENUMS).unwrap();
        succeed(run("build", &["-o".as_ref(), image.as_os_str()]));
        succeed(Command::new(image).output().unwrap());
        for invalid in [
            "function bad(a: Phase, b: Other) -> Bool { a == b }",
            "function bad(a: Phase, b: Phase) -> Bool { a < b }",
            "function bad(a: Payload, b: Payload) -> Bool { a == b }",
            "function bad(a: State, b: State) -> Bool { a == b }",
        ] {
            fs::write(&source, format!("{ENUMS}\n{invalid}\n")).unwrap();
            assert!(
                !run("check", &[]).status.success(),
                "{stage} accepted {invalid}"
            );
        }
    }
}
