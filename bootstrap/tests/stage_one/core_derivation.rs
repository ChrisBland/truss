use super::*;

const PACKAGE: &str = include_str!("../fixtures/clear-words/package.truss");
const LOCK: &str = include_str!("../fixtures/clear-words/package.lock");
const SOURCE: &str = include_str!("../fixtures/clear-words/main.truss");

#[test]
fn verifies_actual_typed_core_and_links_the_loop_and_helper() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("clear-words");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), PACKAGE).unwrap();
    fs::write(package.join("package.lock"), LOCK).unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    let command = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .env("PATH", "/nonexistent")
                .args(args),
        )
    };
    let projection = |name| command(c0, &["verify-core", "--function", name]);
    let receipt = String::from_utf8(succeed(projection("clear_words"))).unwrap();
    assert!(receipt.contains("verified truss-core-model-v1 for clear_words using clear_at"));
    for claim in [
        "no language trap",
        "zero-filled extent",
        "unchanged outside frame",
    ] {
        assert!(receipt.contains(claim));
    }
    assert!(receipt.contains("core-model-sha256"));

    let image = package.join("build/aarch64-apple-darwin/clear-words");
    for compiler in [c0, c1.as_path()] {
        succeed(command(compiler, &["check"]));
        succeed(command(compiler, &["build"]));
        succeed(command(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(&image)));
    }
    let report = String::from_utf8(succeed(command(
        c0,
        &["verify", "--image", image.to_str().unwrap()],
    )))
    .unwrap();
    assert!(report.contains("one closed import-free entry execution"));
    assert!(!checked_function_range(&report, "clear_words").is_empty());
    assert!(!checked_function_range(&report, "clear_at").is_empty());
    let linked = String::from_utf8(succeed(command(
        c0,
        &[
            "verify",
            "--image",
            image.to_str().unwrap(),
            "--function",
            "clear_words",
        ],
    )))
    .unwrap();
    for claim in [
        "symbolic-length UInt64 slice fill",
        "including linked helper clear_at at __text",
        "loop entry, back edge, and exit",
        "returning its old value",
        "image-sha256",
    ] {
        assert!(linked.contains(claim), "{linked}");
    }
    assert!(linked.contains(receipt.lines().last().unwrap()), "{linked}");

    for (before, after, failure) in [
        (
            "ensures words[position] == 0 and result == old(words[position])",
            "ensures result == old(words[position])",
            "helper contract differs",
        ),
        (
            "        invariant position <= words.len\n",
            "",
            "loop requires the verified invariant",
        ),
        (
            "        decreases words.len - position\n",
            "",
            "loop requires the verified decreases measure",
        ),
        (
            "    words[position] = 0",
            "    words[position] = 1",
            "program differs",
        ),
    ] {
        assert!(SOURCE.contains(before));
        fs::write(&entry, SOURCE.replacen(before, after, 1)).unwrap();
        assert_rejected(&projection("clear_words"), &[failure]);
    }

    let renamed = SOURCE
        .replace("clear_words", "wipe_words")
        .replace("clear_at", "wipe_cell")
        .replace("position", "cursor");
    fs::write(&entry, renamed).unwrap();
    let renamed = String::from_utf8(succeed(projection("wipe_words"))).unwrap();
    assert_ne!(receipt, renamed);
    assert_eq!(receipt.lines().last(), renamed.lines().last());
}
