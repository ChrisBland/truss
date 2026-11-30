use super::*;
use truss::digest::sha256;

const MANIFEST: &str =
    include_str!("../../../library/crypto/sha256/tests/erased-stream/package.truss");
const CLIENT: &str = r#"
function main() -> UInt8 imports Hash = Sha256 {
    let mutable state = with_erased(Hash.start(), erased_out(history))
    let accepted = with_erased(Hash.absorb(&mutable state, &"a"), erased_in(history), erased_out(history))
    proof { assert accepted }
    let moved = state
    let mutable output: [UInt8; 32] = [0; 32]
    let complete = with_erased(Hash.finish_state(&moved, &mutable output), erased_in(history))
    proof { assert complete }
    let digest: [UInt8; 32] = [202, 151, 129, 18, 202, 27, 189, 202, 250, 194, 49, 179, 154, 35, 220, 77, 167, 134, 239, 248, 20, 124, 78, 114, 185, 128, 119, 133, 175, 238, 72, 187]
    let mutable index: UInt64 = 0
    while index < 32 invariant index <= 32 decreases 32 - index {
        if output[index] != digest[index] { return 1 }
        index = index + 1
    }
    0
}
"#;

#[test]
fn replays_a_linked_sha256_owner_with_named_history() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let publisher = fixture.0.join("publisher");
    let consumer = fixture.0.join("consumer");
    for root in [&publisher, &consumer] {
        fs::create_dir(root).unwrap();
        fs::write(root.join("package.truss"), MANIFEST).unwrap();
        fs::write(root.join("main.truss"), CLIENT).unwrap();
    }
    compiler_package::copy_dependencies(&publisher);
    succeed(provider_cli(&publisher, "lock", &[]));
    let image = fixture.0.join("published");
    succeed(bounded_output(
        Command::new(&stage_one)
            .current_dir(&publisher)
            .args(["build", "-o"])
            .arg(&image),
    ));

    let caller = fixture.0.join("caller.proof");
    succeed(provider_cli(
        &publisher,
        "prove-caller",
        &["-o".as_ref(), caller.as_os_str()],
    ));
    let release = fixture.0.join("sha256.release");
    succeed(provider_cli(
        &publisher,
        "publish-provider",
        &[
            "--image".as_ref(),
            image.as_os_str(),
            "-o".as_ref(),
            release.as_os_str(),
        ],
    ));
    fs::remove_dir_all(publisher).unwrap();

    let provider_pin = sha256(&fs::read(&release).unwrap()).to_string();
    let caller_bytes = fs::read(&caller).unwrap();
    let caller_pin = sha256(&caller_bytes).to_string();
    succeed(provider_cli(
        &consumer,
        "lock-providers",
        &[
            "--artifact".as_ref(),
            release.as_os_str(),
            "--pin".as_ref(),
            provider_pin.as_ref(),
        ],
    ));

    let linked = fixture.0.join("linked");
    succeed(provider_cli(
        &consumer,
        "link-providers",
        &[
            "--artifact".as_ref(),
            release.as_os_str(),
            "--caller-evidence".as_ref(),
            caller.as_os_str(),
            "--caller-pin".as_ref(),
            caller_pin.as_ref(),
            "--compiler".as_ref(),
            stage_one.as_os_str(),
            "-o".as_ref(),
            linked.as_os_str(),
        ],
    ));
    succeed(bounded_output(&mut Command::new(&linked)));
    assert!(!consumer.join("packages").exists());
    assert!(!consumer.join("build").exists());

    let check_link = |pin: &str| {
        provider_cli(
            &consumer,
            "check-linked-providers",
            &[
                "--artifact".as_ref(),
                release.as_os_str(),
                "--caller-evidence".as_ref(),
                caller.as_os_str(),
                "--caller-pin".as_ref(),
                pin.as_ref(),
                "--image".as_ref(),
                linked.as_os_str(),
            ],
        )
    };
    let report = String::from_utf8(succeed(check_link(&caller_pin))).unwrap();
    assert!(report.contains("verified main and its linked wide calls"));

    let mut changed = caller_bytes;
    *changed.last_mut().unwrap() ^= 1;
    fs::write(&caller, &changed).unwrap();
    let changed_pin = sha256(&changed).to_string();
    assert_rejected(&check_link(&changed_pin), &["proof steps differ"]);
}
