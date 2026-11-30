use super::*;

const SOURCE: &str = include_str!("../../../compiler/proof_content_versions.truss");

const EXERCISE: &str = r#"
function main() -> UInt8 {
    let older = PROOF_BYTES_VERSION_BASE + 1
    let current = older + 1
    let newer = current + 1
    let mutable flow: [UnsignedWord; 4] = [older, current, 0, current]
    if proof_publish_write_version(&mutable flow, 1, newer) == false
        or flow[0] != older or flow[1] != newer or flow[2] != 0 or flow[3] != current { return 1 }
    if proof_publish_write_version(&mutable flow, 1, older)
        or proof_publish_write_version(&mutable flow, 1, newer)
        or proof_publish_write_version(&mutable flow, 2, newer)
        or proof_publish_write_version(&mutable flow, 4, newer)
        or flow[0] != older or flow[1] != newer or flow[2] != 0 or flow[3] != current { return 2 }

    let mutable history: [UnsignedWord; 4] = [0, 0, current, older]
    if proof_retained_write_parent(&history, 2, current) != older
        or proof_retained_write_parent(&history, 3, current) != 0
        or proof_retained_write_parent(&history, 4, current) != 0 { return 3 }
    history[2] = newer
    if proof_retained_write_parent(&history, 2, current) != 0 { return 4 }
    history[3] = newer
    if proof_retained_write_parent(&history, 2, newer) != 0 { return 5 }
    history[3] = PROOF_BYTES_VERSION_BASE
    if proof_retained_write_parent(&history, 2, newer) != 0 { return 6 }
    0
}
"#;

#[test]
fn both_compilers_check_live_write_generations_and_reject_stale_rows() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("content-versions");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"content-versions\" {}\n",
    )
    .unwrap();
    fs::write(package.join("main.truss"), EXERCISE).unwrap();
    let implementation = package.join("proof_content_versions.truss");
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let run =
            |args: &[&str]| bounded_output(Command::new(compiler).current_dir(&package).args(args));
        fs::write(&implementation, SOURCE).unwrap();
        succeed(run(&["lock"]));
        succeed(run(&["build"]));
        succeed(run(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/content-versions"),
        )));
        for (original, mutation) in [
            ("flow[slot] = next", "flow[0] = next"),
            ("next <= flow[slot]", "next < flow[slot]"),
            (" or engine[row] != child", ""),
            ("previous >= child", "previous > child"),
        ] {
            assert_eq!(SOURCE.matches(original).count(), 1);
            fs::write(&implementation, SOURCE.replace(original, mutation)).unwrap();
            assert_rejected(&run(&["check"]), &["source verification failed"]);
        }
    }
}
