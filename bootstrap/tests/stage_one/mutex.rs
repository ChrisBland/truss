use super::*;

const APPLICATION: &str = include_str!("../fixtures/mutex-transactions.truss");

const TAGGED_STATE: &str = r#"
// The option and byte array each occupy two words. The entire record
// uses seven words, which becomes eight with the snapshot's Option tag.
record State {
    entry: Option<UInt64>,
    bytes: [UInt8; 13],
    low: UInt64,
    high: UInt64,
    marker: UInt64,
}

function ordered(value: &State) -> Bool effects { read(value) } terminates {
    match value.entry {
        Some(entry) => value.low <= entry and entry <= value.high and value.bytes[12] == 9,
        None => false,
    }
}

function accepted(value: &mutable State) -> () effects { write(value) } terminates {
    value.entry = Some(UInt64(19))
    value.high = 20
    value.bytes[0] = 4
}

function rejected(value: &mutable State) -> () effects { write(value) } terminates {
    value.entry = None
    value.high = 2
    value.bytes[12] = 1
}

function main() -> UInt8 effects { host_io } {
    let initial = State { entry: Some(UInt64(11)), bytes: [9; 13], low: 10, high: 12, marker: 1337 }
    let handle = match mutex(initial, ordered) {
        Success(found) => found,
        Error(_) => { return 1 },
    }
    defer release_mutex(handle)
    match try_update_mutex(handle, accepted) {
        Updated => {},
        Busy => { return 2 },
        Rejected => { return 3 },
    };
    match try_update_mutex(handle, rejected) {
        Rejected => {},
        Busy => { return 4 },
        Updated => { return 5 },
    };
    match snapshot_mutex(handle) {
        Some(state) => {
            if state.low != 10 or state.high != 20 or state.marker != 1337
                or state.bytes[0] != 4 or state.bytes[12] != 9 { return 6 }
            match state.entry {
                Some(entry) => if entry == 19 { 0 } else { 7 },
                None => 8,
            }
        },
        None => 9,
    }
}
"#;

#[test]
fn both_compilers_commit_only_valid_mutex_transactions_across_tasks() {
    let fixture = Fixture::new();
    let stage_one = fixture.build_stage_one_with_sources();
    let package = fixture.0.join("mutex");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"mutex-transactions\" {}\n",
    )
    .unwrap();
    let source = package.join("main.truss");
    fs::write(&source, APPLICATION).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let targets = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let compiler = |target: &Path, args: &[&str]| {
        Command::new(target)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args)
            .output()
            .unwrap()
    };
    let image = package.join("build/aarch64-apple-darwin/mutex-transactions");
    for target in targets {
        succeed(compiler(target, &["build"]));
        succeed(compiler(target, &["check", "--replay-only"]));
        for _ in 0..12 {
            succeed(Command::new(&image).output().unwrap());
        }
        if target == stage_one {
            let report = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            for premise in [
                "os_unfair_lock_lock.acquire",
                "os_unfair_lock_trylock.acquire",
                "os_unfair_lock_unlock.release",
                "immutable thunk installed by its constructor",
            ] {
                assert!(report.contains(premise), "{report}");
            }
            let transaction = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &["--mutex".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            for claim in [
                "verified 4 linked mutex callbacks",
                "mutex predicate ordered",
                "mutex update increment",
                "mutex update invalid",
                "mutex update valid",
                "Busy and Rejected make no protected-state writes",
            ] {
                assert!(transaction.contains(claim), "{transaction}");
            }
        }
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    for broken in [
        APPLICATION.replace(
            "effects { read(value) } terminates",
            "effects { read(value) }",
        ),
        APPLICATION.replace("defer release_mutex(handle)", "release_mutex(handle)"),
        APPLICATION.replace("release_mutex(one.handle)", ""),
    ] {
        fs::write(&source, broken).unwrap();
        for target in targets {
            assert!(!compiler(target, &["check"]).status.success());
        }
    }

    fs::write(&source, TAGGED_STATE).unwrap();
    for target in targets {
        succeed(compiler(target, &["build"]));
        succeed(compiler(target, &["check", "--replay-only"]));
        succeed(Command::new(&image).output().unwrap());
        if target == stage_one {
            succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            ));
            let outside_subset = provider_cli(
                &package,
                "verify",
                &["--mutex".as_ref(), "--image".as_ref(), image.as_os_str()],
            );
            assert!(
                !outside_subset.status.success()
                    && String::from_utf8_lossy(&outside_subset.stderr)
                        .contains("linked mutex predicate"),
                "{outside_subset:?}"
            );
        }
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    fs::write(&source, APPLICATION).unwrap();
    let tree = fixture.0.join("compiler");
    let encoder = tree.join("mutex_native.truss");
    let original = fs::read_to_string(&encoder).unwrap();
    let wrong = original.replace("rejected, A64_CBZ)", "rejected, A64_CBNZ)");
    assert_ne!(wrong, original);
    fs::write(&encoder, wrong).unwrap();
    let changed = fixture.0.join("changed");
    fixture.bootstrap(&tree, &changed);
    succeed(compiler(&changed, &["build"]));
    let report = provider_cli(
        &package,
        "verify",
        &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
    );
    assert!(!report.status.success());
    assert!(
        String::from_utf8_lossy(&report.stderr).contains("linked host adapter differs"),
        "{report:?}"
    );
}
