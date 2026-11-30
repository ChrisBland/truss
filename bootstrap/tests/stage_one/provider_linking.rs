use super::*;
use truss::digest::sha256;

const CONTRACT: &str = include_str!("../fixtures/queue-contract.truss");
const RING: &str = include_str!("../fixtures/ring-provider.truss");
const ADJUST_CONTRACT: &str = r#"
contract ByteAdjust {
    function adjust(value: UInt8) -> UInt8
        requires value < 255 ensures result == value + 1 terminates
    function preserve(value: UInt8) -> UInt8 ensures result == value terminates
}
"#;
const ADJUST_PROVIDER: &str = r#"
implementation PlusOne of ByteAdjust {
    function preserve(value: UInt8) -> UInt8 { value }
    function adjust(value: UInt8) -> UInt8 { preserve(value) + 1 }
}
"#;
const QUEUE_PROBE: &str = r#"
function main() -> UInt8 imports Q = ByteQueue {
    let mutable queue = Q.empty()
    let capacity = Q.capacity()
    let pushed = Q.push(&mutable queue, 73)
    let value = match Q.pop(&mutable queue) { Some(byte) => byte, None => 0, }
    if capacity == 4 and value == 73 { 0 } else { 1 }
}
"#;
const ADJUST_PROBE: &str = r#"
function main() -> UInt8 imports B = ByteAdjust {
    if B.adjust(28) == 29 { 0 } else { 1 }
}
"#;
const CALLER: &str = r#"
function main() -> UInt8 imports Q = ByteQueue, B = ByteAdjust {
    let mutable queue = Q.empty()
    let capacity = Q.capacity()
    let adjusted = B.adjust(28)
    proof {
        assert capacity == 4
        assert adjusted == 29
    }
    let first = Q.push(&mutable queue, 17)
    let second = Q.push(&mutable queue, adjusted)
    let a = match Q.pop(&mutable queue) { Some(byte) => byte, None => 0, }
    let b = match Q.pop(&mutable queue) { Some(byte) => byte, None => 0, }
    if a == 17 and b == 29 { 0 } else { 1 }
}
"#;

struct Provider<'a> {
    contract: &'a str,
    requirement: &'a str,
    provider: &'a str,
    contract_source: &'a str,
    provider_source: &'a str,
}

impl Provider<'_> {
    fn declarations(&self) -> String {
        format!(
            "requires {} from \"{}\" version \"1.0.0\"\nbind {} to provider \"{}\" version \"1.0.0\"\n",
            self.contract, self.requirement, self.contract, self.provider
        )
    }

    fn populate(&self, root: &Path) {
        for (coordinate, source) in [
            (self.requirement, self.contract_source),
            (self.provider, self.provider_source),
        ] {
            let directory = root.join("packages").join(coordinate).join("1.0.0");
            fs::create_dir_all(&directory).unwrap();
            fs::write(
                directory.join("package.truss"),
                format!("package \"{coordinate}\" {{}}\n"),
            )
            .unwrap();
            fs::write(directory.join("module.truss"), source).unwrap();
        }
    }
}

fn prepare(
    root: &Path,
    name: &str,
    source: &str,
    providers: &[&Provider<'_>],
    dependency_store: bool,
) {
    fs::create_dir(root).unwrap();
    let declarations: String = providers
        .iter()
        .map(|provider| provider.declarations())
        .collect();
    fs::write(
        root.join("package.truss"),
        format!("package \"{name}\" {{\n{declarations}}}\n"),
    )
    .unwrap();
    fs::write(root.join("main.truss"), source).unwrap();
    if dependency_store {
        for provider in providers {
            provider.populate(root);
        }
        succeed(provider_cli(root, "lock", &[]));
    }
}

#[test]
fn portable_caller_evidence_is_independent_of_a_private_legacy_fingerprint() {
    let fixture = Fixture::new();
    let plain = Provider {
        contract: "ByteAdjust",
        requirement: "test/byte-adjust",
        provider: "test/plain",
        contract_source: ADJUST_CONTRACT,
        provider_source: ADJUST_PROVIDER,
    };
    let with_fingerprint = ADJUST_PROVIDER.replace(
        "    function preserve",
        r#"    private function empty_fingerprint(key: &Slice<UInt8>) -> UInt64
        effects { read(key) }
        requires key.len == 0
        ensures fnv1a64_fold(key, 0, key.len, result)
        terminates
    { 14695981039346656037 }
    function preserve"#,
    );
    let historical = Provider {
        provider: "test/historical",
        provider_source: &with_fingerprint,
        ..plain
    };
    let evidence = fixture.0.join("caller.proof");
    let mut proofs = Vec::new();
    for (directory, provider) in [("plain", &plain), ("historical", &historical)] {
        let root = fixture.0.join(directory);
        prepare(&root, "client", ADJUST_PROBE, &[provider], true);
        succeed(provider_cli(
            &root,
            "prove-caller",
            &["-o".as_ref(), evidence.as_os_str()],
        ));
        proofs.push(fs::read(&evidence).unwrap());
        let pin = sha256(&proofs[0]).to_string();
        succeed(provider_cli(
            &root,
            "check-caller",
            &[
                "--caller-evidence".as_ref(),
                evidence.as_os_str(),
                "--caller-pin".as_ref(),
                pin.as_ref(),
            ],
        ));
    }
    assert_eq!(proofs[0], proofs[1]);
}

struct Publication {
    path: PathBuf,
    pin: String,
}

fn publish(
    scratch: &Path,
    mirror: &Path,
    compiler: &Path,
    name: &str,
    provider: &Provider<'_>,
    probe: &str,
) -> (Publication, String, Vec<u8>) {
    let publisher = scratch.join(name);
    prepare(&publisher, name, probe, &[provider], true);
    let image = publisher.join("probe");
    succeed(
        Command::new(compiler)
            .env_clear()
            .env("PATH", "/nonexistent")
            .current_dir(&publisher)
            .args(["build", "-o"])
            .arg(&image)
            .output()
            .unwrap(),
    );
    succeed(Command::new(&image).output().unwrap());
    let report = String::from_utf8(succeed(provider_cli(
        &publisher,
        "verify",
        &["--image".as_ref(), image.as_os_str()],
    )))
    .unwrap();
    let path = mirror.join(format!("{name}.release"));
    succeed(provider_cli(
        &publisher,
        "publish-provider",
        &[
            "--image".as_ref(),
            image.as_os_str(),
            "-o".as_ref(),
            path.as_os_str(),
        ],
    ));
    let pin = sha256(&fs::read(&path).unwrap()).to_string();
    let bytes = fs::read(image).unwrap();
    fs::remove_dir_all(publisher).unwrap();
    (Publication { path, pin }, report, bytes)
}

fn approval(root: &Path, releases: &[&Publication]) -> Vec<u8> {
    let args = releases
        .iter()
        .flat_map(|release| {
            [
                "--artifact".as_ref(),
                release.path.as_os_str(),
                "--pin".as_ref(),
                release.pin.as_ref(),
            ]
        })
        .collect::<Vec<_>>();
    succeed(provider_cli(root, "lock-providers", &args));
    fs::read(root.join("package.lock")).unwrap()
}

fn link(
    root: &Path,
    releases: &[&Path],
    compiler: &Path,
    caller: &Publication,
    output: &Path,
) -> Output {
    let mut args = vec![
        "--compiler".as_ref(),
        compiler.as_os_str(),
        "--caller-evidence".as_ref(),
        caller.path.as_os_str(),
        "--caller-pin".as_ref(),
        caller.pin.as_ref(),
        "-o".as_ref(),
        output.as_os_str(),
    ];
    args.extend(
        releases
            .iter()
            .flat_map(|path| ["--artifact".as_ref(), path.as_os_str()]),
    );
    provider_cli(root, "link-providers", &args)
}

fn branch_to_preserve(image: &[u8], report: &str) -> u32 {
    let text = &image[machine_text_range(image)];
    let range = checked_function_range(report, "adjust");
    text[range]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&word| u32::from_le_bytes(word))
        .find(|word| word & 0xfc00_0000 == 0x9400_0000)
        .expect("adjust calls preserve")
}

fn adjust_operation_key(name: &str) -> Vec<u8> {
    let mut key = Vec::new();
    for field in [
        "charlie/plus-one",
        "1.0.0",
        "net/byte-adjust",
        "1.0.0",
        "ByteAdjust",
        name,
    ] {
        key.extend((field.len() as u32).to_le_bytes());
        key.extend(field.as_bytes());
    }
    key
}

fn misdirect_adjust_call(release: &Publication, mirror: &Path) -> Publication {
    let mut bytes = fs::read(&release.path).unwrap();
    let target = adjust_operation_key("preserve");
    let sites = bytes
        .windows(target.len())
        .enumerate()
        .filter_map(|(offset, window)| (window == target).then_some(offset))
        .collect::<Vec<_>>();
    let [relocation, _body_key] = sites.as_slice() else {
        panic!("expected the callee in adjust's relocation and preserve's operation key");
    };
    let end = relocation + target.len();
    bytes[end - b"mismatch".len()..end].copy_from_slice(b"mismatch");
    let path = mirror.join("wrong-target.release");
    fs::write(&path, &bytes).unwrap();
    Publication {
        path,
        pin: sha256(&bytes).to_string(),
    }
}

fn change_adjust_result_width(release: &Publication, mirror: &Path) -> Publication {
    let mut bytes = fs::read(&release.path).unwrap();
    assert!(bytes.starts_with(b"TRUSPR\x03\0aarch64-apple-darwin\x01"));
    let operation = adjust_operation_key("adjust");
    let matches = bytes
        .windows(operation.len())
        .enumerate()
        .filter_map(|(offset, window)| (window == operation).then_some(offset))
        .collect::<Vec<_>>();
    let [at] = matches.as_slice() else {
        panic!("expected exactly one published adjust operation");
    };
    let signature = at + operation.len();
    assert_eq!(&bytes[signature..signature + 6], &[1, 0, 0, 0, 1, 1]);
    bytes[signature + 5] = 2;
    let path = mirror.join("wrong-result-width.release");
    fs::write(&path, &bytes).unwrap();
    Publication {
        path,
        pin: sha256(&bytes).to_string(),
    }
}

fn reject(output: Output, message: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && stderr.contains(message),
        "expected {message:?} in {stderr}"
    );
}

#[test]
fn relinks_specialized_bodies_across_distinct_type_numberings() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let mirror = fixture.0.join("mirror");
    fs::create_dir(&mirror).unwrap();
    let seed = "record Seed { n: UInt8, a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8, f: UInt8, g: UInt8, h: UInt8 }";
    let contract = format!(
        "{seed}\nrecord Wrap<Value> {{ value: Value }}\ncontract Keep {{ function keep<Value>(value: Value) -> Value terminates }}"
    );
    let provider = Provider {
        contract: "Keep",
        requirement: "example/wrapped-values",
        provider: "example/pass-values",
        contract_source: &contract,
        provider_source: r#"
implementation PassValues of Keep {
    function keep<Value>(value: Value) -> Value { relay<Value>(value) }
    private function relay<Value>(value: Value) -> Value terminates { value }
}
"#,
    };
    let application = r#"
function main() -> UInt8 imports M = Keep {
    let wide: M.Wrap<M.Wrap<M.Wrap<M.Seed>>> = M.Wrap { value: M.Wrap { value: M.Wrap {
        value: M.Seed { n: 73, a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8 },
    } } }
    let copied = M.keep<M.Wrap<M.Wrap<M.Wrap<M.Seed>>>>(wide)
    let byte: M.Wrap<M.Wrap<M.Wrap<UInt8>>> = M.Wrap { value: M.Wrap { value: M.Wrap { value: 8 } } }
    let small = M.keep<M.Wrap<M.Wrap<M.Wrap<UInt8>>>>(byte)
    if copied.value.value.value.n == 73 and small.value.value.value == 8 { 0 } else { 5 }
}
"#;
    let (release, report, _) = publish(
        &fixture.0,
        &mirror,
        &compiler,
        "nested-publisher",
        &provider,
        application,
    );
    assert!(report.contains("linked stack arguments and indirect results"));
    let encoded = fs::read(&release.path).unwrap();
    assert!(encoded.starts_with(b"TRUSPR\x05\0aarch64-apple-darwin\x02"));

    for (name, source, admitted) in [
        (
            "nested-client",
            format!("record Noise {{ n: UInt8 }}\n{application}"),
            true,
        ),
        (
            "wrong-nominal-type",
            format!("{seed}\n{}", application.replace("M.Seed", "Seed")),
            false,
        ),
    ] {
        let author = fixture.0.join(format!("{name}-author"));
        prepare(&author, name, &source, &[&provider], true);
        let path = mirror.join(format!("{name}.proof"));
        succeed(provider_cli(
            &author,
            "prove-caller",
            &["-o".as_ref(), path.as_os_str()],
        ));
        let caller = Publication {
            pin: sha256(&fs::read(&path).unwrap()).to_string(),
            path,
        };
        fs::remove_dir_all(author).unwrap();

        let consumer = fixture.0.join(name);
        prepare(&consumer, name, &source, &[&provider], false);
        approval(&consumer, &[&release]);
        let output = consumer.join("client");
        let linked = link(&consumer, &[&release.path], &compiler, &caller, &output);
        if admitted {
            let report = String::from_utf8(succeed(linked)).unwrap();
            assert!(report.contains(&format!("caller-sha256 {}", caller.pin)));
            assert!(!consumer.join("packages").exists());
            succeed(Command::new(&output).output().unwrap());
        } else {
            reject(linked, "approved releases lack native body for keep");
            assert!(!output.exists());
        }
    }
}

#[test]
fn relinks_a_hosted_caller_from_a_pinned_pure_release() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let mirror = fixture.0.join("mirror");
    fs::create_dir(&mirror).unwrap();
    let adjust = Provider {
        contract: "ByteAdjust",
        requirement: "net/byte-adjust",
        provider: "charlie/plus-one",
        contract_source: ADJUST_CONTRACT,
        provider_source: ADJUST_PROVIDER,
    };
    let (release, _, _) = publish(
        &fixture.0,
        &mirror,
        &compiler,
        "adjust-probe",
        &adjust,
        ADJUST_PROBE,
    );
    let source = r#"
function main() -> UInt8 imports B = ByteAdjust effects { read_stdin, write_stdout } {
    if read_byte() != 120 { return 2 }
    let adjusted = B.adjust(64)
    proof { assert adjusted == 65 }
    write_byte(adjusted)
    write_byte(adjusted)
    0
}
"#;
    let author = fixture.0.join("author");
    prepare(&author, "hosted-client", source, &[&adjust], true);
    let path = mirror.join("caller.proof");
    succeed(provider_cli(
        &author,
        "prove-caller",
        &["-o".as_ref(), path.as_os_str()],
    ));
    let proof = fs::read(&path).unwrap();
    let caller = Publication {
        path,
        pin: sha256(&proof).to_string(),
    };
    fs::remove_dir_all(author).unwrap();

    let consumer = fixture.0.join("consumer");
    prepare(&consumer, "hosted-client", source, &[&adjust], false);
    approval(&consumer, &[&release]);
    let image = consumer.join("client");
    let report = String::from_utf8(succeed(link(
        &consumer,
        &[&release.path],
        &compiler,
        &caller,
        &image,
    )))
    .unwrap();
    assert!(report.contains("verified linked provider bodies and hosted ABI adapters"));
    assert!(report.contains("premise compiled hosted caller semantics"));
    assert!(report.contains(
        "resolved 3 import sites in the bound call graph, 3 import sites in the full image"
    ));
    assert!(report.contains("assumption darwin.libSystem.getchar.v1"));
    assert_eq!(
        report
            .matches("assumption darwin.libSystem.putchar.v1")
            .count(),
        1
    );
    assert!(!checked_function_range(&report, "adjust").is_empty());
    assert!(!checked_function_range(&report, "preserve").is_empty());
    assert!(!consumer.join("packages").exists());
    let input = fixture.0.join("input");
    fs::write(&input, b"x").unwrap();
    assert_eq!(
        succeed(
            Command::new(&image)
                .stdin(File::open(input).unwrap())
                .output()
                .unwrap()
        ),
        b"AA",
    );
    let linked = fs::read(&image).unwrap();
    assert!(report.contains(&format!("image-sha256 {}", sha256(&linked))));
    assert_eq!(fs::read(&caller.path).unwrap(), proof);

    // Approve a different pin carrying the same checked source snapshots and
    // proof receipt. The native body still has to satisfy the linked check.
    let mut changed = fs::read(&release.path).unwrap();
    let key = adjust_operation_key("preserve");
    let offsets: Vec<_> = changed
        .windows(key.len())
        .enumerate()
        .filter_map(|(offset, bytes)| (bytes == key).then_some(offset))
        .collect();
    let [_, body] = offsets.as_slice() else {
        panic!("expected preserve relocation and body key");
    };
    let signature = body + key.len();
    assert_eq!(&changed[signature..signature + 6], &[1, 0, 0, 0, 1, 1]);
    let start = signature + 10;
    let size = u32::from_le_bytes(changed[signature + 6..start].try_into().unwrap()) as usize;
    let last = &mut changed[start + size - 4..start + size];
    assert_eq!(last, 0xd65f_03c0_u32.to_le_bytes()); // RET
    last.copy_from_slice(&0xd420_0000_u32.to_le_bytes()); // BRK #0
    let path = mirror.join("bad-preserve.release");
    fs::write(&path, &changed).unwrap();
    let bad = Publication {
        path,
        pin: sha256(&changed).to_string(),
    };
    approval(&consumer, &[&bad]);
    reject(
        link(&consumer, &[&bad.path], &compiler, &caller, &image),
        "linked body differs from preserve",
    );
    assert_eq!(fs::read(image).unwrap(), linked);
}

#[test]
fn publishes_and_checks_stack_arguments_and_indirect_results() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let mirror = fixture.0.join("mirror");
    fs::create_dir(&mirror).unwrap();
    let provider = Provider {
        contract: "WideAdjust",
        requirement: "net/wide-adjust",
        provider: "local/wide-adjust",
        contract_source: r#"
record Wide { a: UInt8, b: UInt8, c: UInt8, d: UInt8, e: UInt8, f: UInt8, g: UInt8, h: UInt8, i: UInt8 }
contract WideAdjust {
    function update(value: Wide, last: UInt8) -> Wide ensures result.i == last terminates
}
"#,
        provider_source: r#"
implementation InlineWideAdjust of WideAdjust {
    function update(value: Wide, last: UInt8) -> Wide {
        let mutable result = value
        result.i = last
        result
    }
}
"#,
    };
    let application = r#"
function main() -> UInt8 imports W = WideAdjust {
    let seed = W.Wide { a: 11, b: 12, c: 13, d: 14, e: 15, f: 16, g: 17, h: 18, i: 19 }
    let value = W.update(seed, 37)
    proof { assert value.i == 37 }
    if value.a == 11 and value.h == 18 and value.i == 37 { 0 } else { 1 }
}
"#;
    let (release, report, _) = publish(
        &fixture.0,
        &mirror,
        &compiler,
        "wide-probe",
        &provider,
        application,
    );
    assert!(report.contains("linked stack arguments and indirect results"));
    assert!(!checked_function_range(&report, "update").is_empty());
    let released = fs::read(&release.path).unwrap();
    let abi_header = b"TRUSPR\x03\0aarch64-apple-darwin\x02";
    assert!(released.starts_with(abi_header));

    let author = fixture.0.join("author");
    prepare(&author, "wide-client", application, &[&provider], true);
    let path = mirror.join("caller.proof");
    succeed(provider_cli(
        &author,
        "prove-caller",
        &["-o".as_ref(), path.as_os_str()],
    ));
    let proof = fs::read(&path).unwrap();
    let caller = Publication {
        path,
        pin: sha256(&proof).to_string(),
    };
    fs::remove_dir_all(author).unwrap();

    let consumer = fixture.0.join("consumer");
    prepare(&consumer, "wide-client", application, &[&provider], false);
    approval(&consumer, &[&release]);
    let output = consumer.join("client");
    let report = String::from_utf8(succeed(link(
        &consumer,
        &[&release.path],
        &compiler,
        &caller,
        &output,
    )))
    .unwrap();
    assert!(report.contains(&format!("caller-sha256 {}", caller.pin)));
    assert!(!checked_function_range(&report, "update").is_empty());
    assert_eq!(fs::read(&caller.path).unwrap(), proof);
    assert!(!consumer.join("packages").exists());
    succeed(Command::new(&output).output().unwrap());
    let linked = fs::read(&output).unwrap();

    let mut wrong_abi = released.clone();
    wrong_abi[abi_header.len() - 1] = 1;
    let path = mirror.join("wrong-abi.release");
    fs::write(&path, &wrong_abi).unwrap();
    let pin = sha256(&wrong_abi).to_string();
    reject(
        provider_cli(
            &consumer,
            "lock-providers",
            &[
                "--artifact".as_ref(),
                path.as_os_str(),
                "--pin".as_ref(),
                pin.as_ref(),
            ],
        ),
        "register ABI revision cannot describe stack arguments or indirect results",
    );

    for (name, instruction, replacement, error) in [
        // Replace STR X9, [X8, #64] with MOV X9, X9.
        (
            "missing-result",
            0xf900_2109_u32,
            0xaa09_03e9_u32,
            "uninitialized or opaque",
        ),
        // Read the ninth argument word in place of the tenth.
        (
            "wrong-stack-argument",
            0xf940_17a9,
            0xf940_13a9,
            "native update return or trap differs",
        ),
    ] {
        let mut bytes = released.clone();
        let instruction = instruction.to_le_bytes();
        let positions: Vec<_> = bytes
            .windows(4)
            .enumerate()
            .filter_map(|(at, window)| (window == instruction).then_some(at))
            .collect();
        let [at] = positions.as_slice() else {
            panic!("expected one instruction to change in {name}")
        };
        bytes[*at..*at + 4].copy_from_slice(&replacement.to_le_bytes());
        let path = mirror.join(format!("{name}.release"));
        fs::write(&path, &bytes).unwrap();
        let changed = Publication {
            path,
            pin: sha256(&bytes).to_string(),
        };
        approval(&consumer, &[&changed]);
        reject(
            link(&consumer, &[&changed.path], &compiler, &caller, &output),
            error,
        );
        assert_eq!(fs::read(&output).unwrap(), linked);
    }
}

#[test]
fn links_independent_native_releases_with_the_same_caller_proof_after_a_layout_swap() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let mirror = fixture.0.join("mirror");
    fs::create_dir(&mirror).unwrap();
    let padded_source = RING
        .replace("implementation Ring", "implementation Padded")
        .replace(
            "head: UnsignedWord, length: UnsignedWord, slots: [UInt8; 4]",
            "slots: [UInt8; 4], padding: [UInt8; 8], length: UnsignedWord, head: UnsignedWord",
        )
        .replace("slots: [0; 4] }", "slots: [0; 4], padding: [0; 8] }");
    let ring = Provider {
        contract: "ByteQueue",
        requirement: "net/byte-queue",
        provider: "alice/ring",
        contract_source: CONTRACT,
        provider_source: RING,
    };
    let padded = Provider {
        provider: "bob/padded",
        provider_source: &padded_source,
        ..ring
    };
    let adjust = Provider {
        contract: "ByteAdjust",
        requirement: "net/byte-adjust",
        provider: "charlie/plus-one",
        contract_source: ADJUST_CONTRACT,
        provider_source: ADJUST_PROVIDER,
    };
    let (adjust_release, probe_report, probe_image) = publish(
        &fixture.0,
        &mirror,
        &compiler,
        "adjust-probe",
        &adjust,
        ADJUST_PROBE,
    );
    let original_branch = branch_to_preserve(&probe_image, &probe_report);
    let wrong_target = misdirect_adjust_call(&adjust_release, &mirror);
    let wrong_width = change_adjust_result_width(&adjust_release, &mirror);
    let (ring_release, _, _) = publish(
        &fixture.0,
        &mirror,
        &compiler,
        "ring-probe",
        &ring,
        QUEUE_PROBE,
    );
    let (padded_release, _, _) = publish(
        &fixture.0,
        &mirror,
        &compiler,
        "padded-probe",
        &padded,
        QUEUE_PROBE,
    );

    let author = fixture.0.join("author");
    prepare(&author, "application", CALLER, &[&ring, &adjust], true);
    let path = mirror.join("caller.proof");
    succeed(provider_cli(
        &author,
        "prove-caller",
        &["-o".as_ref(), path.as_os_str()],
    ));
    let proof = fs::read(&path).unwrap();
    let caller = Publication {
        path,
        pin: sha256(&proof).to_string(),
    };
    fs::remove_dir_all(author).unwrap();

    for (queue, release) in [(&ring, &ring_release), (&padded, &padded_release)] {
        let approved = fixture.0.join(release.path.file_stem().unwrap());
        prepare(&approved, "application", CALLER, &[queue, &adjust], false);
        let lock = approval(&approved, &[release, &adjust_release]);
        assert_eq!(lock, approval(&approved, &[&adjust_release, release]));
        let lock_text = String::from_utf8_lossy(&lock);
        assert_eq!(
            lock_text
                .lines()
                .filter(|line| line.starts_with("realization "))
                .count(),
            2
        );
        let output = approved.join("application");
        let paths = [release.path.as_path(), adjust_release.path.as_path()];
        let report = String::from_utf8(succeed(link(
            &approved, &paths, &compiler, &caller, &output,
        )))
        .unwrap();
        for publication in [release, &adjust_release] {
            assert!(lock_text.contains(&format!("realization {}", publication.pin)));
            assert!(report.contains(&format!("linked-provider-sha256 {}", publication.pin)));
        }
        assert!(report.contains(&format!("caller-sha256 {}", caller.pin)));
        assert!(report.contains(&format!("lock-sha256 {}", sha256(&lock))));
        assert_eq!(fs::read(&caller.path).unwrap(), proof);
        assert!(!approved.join("packages").exists());
        assert!(!approved.join("build").exists());
        succeed(Command::new(&output).output().unwrap());
        let image = fs::read(&output).unwrap();
        assert_ne!(branch_to_preserve(&image, &report), original_branch);

        reject(
            link(&approved, &paths[..1], &compiler, &caller, &output),
            "supply each approved provider release once",
        );
        let mut tampered = fs::read(&adjust_release.path).unwrap();
        let last = tampered.len() - 1;
        tampered[last] ^= 1;
        let tampered_path = mirror.join("tampered.release");
        fs::write(&tampered_path, tampered).unwrap();
        reject(
            link(
                &approved,
                &[paths[0], &tampered_path],
                &compiler,
                &caller,
                &output,
            ),
            "differs from the approved provider realization pins",
        );
        approval(&approved, &[release, &wrong_target]);
        reject(
            link(
                &approved,
                &[paths[0], &wrong_target.path],
                &compiler,
                &caller,
                &output,
            ),
            "released call destination differs from approved source",
        );
        assert_eq!(fs::read(&output).unwrap(), image);

        approval(&approved, &[release, &wrong_width]);
        reject(
            link(
                &approved,
                &[paths[0], &wrong_width.path],
                &compiler,
                &caller,
                &output,
            ),
            "released call ABI differs from approved signature for adjust",
        );
        assert_eq!(fs::read(&output).unwrap(), image);
    }
}

#[test]
fn caller_object_emits_traps_instead_of_compiling_provider_bodies() {
    use std::os::unix::fs::PermissionsExt;

    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let invalid = ADJUST_PROVIDER.replace("{ value }", "{ false }");
    let adjust = Provider {
        contract: "ByteAdjust",
        requirement: "net/byte-adjust",
        provider: "charlie/plus-one",
        contract_source: ADJUST_CONTRACT,
        provider_source: &invalid,
    };
    let scratch = fixture.0.join("caller");
    prepare(&scratch, "caller", ADJUST_PROBE, &[&adjust], true);
    let compile = |action: &str, path: &Path| {
        Command::new(&compiler)
            .env_clear()
            .env("PATH", "/nonexistent")
            .current_dir(&scratch)
            .args([action, "-o"])
            .arg(path)
            .output()
            .unwrap()
    };
    assert!(!compile("build", &scratch.join("invalid")).status.success());

    let object = scratch.join("caller.object");
    succeed(compile("caller-object", &object));
    assert_eq!(
        fs::metadata(&object).unwrap().permissions().mode() & 0o111,
        0
    );
    let bytes = fs::read(object).unwrap();
    let traps = bytes[machine_text_range(&bytes)]
        .as_chunks::<4>()
        .0
        .iter()
        .filter(|&&word| u32::from_le_bytes(word) == 0xd420_0000)
        .count();
    assert_eq!(traps, 3, "two provider stubs and the terminal trap");
}
