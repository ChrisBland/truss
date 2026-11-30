use super::*;

const RESERVATION_CONTRACT: &str =
    include_str!("../fixtures/owned-reservation/reservation_buffer.truss");
const RESERVATION_PROVIDER: &str =
    include_str!("../fixtures/owned-reservation/inline_reservation_buffer.truss");
const RESERVATION_PROVIDER_PATH: &str =
    "packages/example/inline-reservation-buffer/1.0.0/inline_reservation_buffer.truss";

fn prepare_reservation(fixture: &Fixture, source: &str) -> PathBuf {
    let package = fixture.0.join("reservation-client");
    let provider = package.join(RESERVATION_PROVIDER_PATH);
    let contract =
        package.join("packages/example/reservation-buffer/1.0.0/reservation_buffer.truss");
    for (name, path, definition) in [
        ("reservation-buffer", contract, RESERVATION_CONTRACT),
        ("inline-reservation-buffer", provider, RESERVATION_PROVIDER),
    ] {
        let release = path.parent().unwrap();
        fs::create_dir_all(release).unwrap();
        fs::write(
            release.join("package.truss"),
            format!("package \"example/{name}\" {{}}\n"),
        )
        .unwrap();
        fs::write(path, definition).unwrap();
    }
    fs::write(
        package.join("package.truss"),
        r#"package "reservation-client" {
    requires ReservationBuffer from "example/reservation-buffer" version "1.0.0"
    bind ReservationBuffer to provider "example/inline-reservation-buffer" version "1.0.0"
}
"#,
    )
    .unwrap();
    fs::write(package.join("main.truss"), source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    package
}

fn stage_one(compiler: &Path, package: &Path, verb: &str, output: Option<&Path>) -> Output {
    let mut command = Command::new(compiler);
    command
        .env("PATH", "/nonexistent")
        .current_dir(package)
        .arg(verb);
    if let Some(path) = output {
        command.arg("-o").arg(path);
    }
    command.output().unwrap()
}

#[test]
fn both_compilers_build_owned_buffer_ranges_from_published_releases() {
    let fixture = Fixture::new();
    let self_hosted = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("owned-buffer-ranges");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        include_str!("../../../library/memory/owned-buffer/tests/ranges/package.truss"),
    )
    .unwrap();
    fs::write(
        package.join("main.truss"),
        include_str!("../../../library/memory/owned-buffer/tests/ranges/main.truss"),
    )
    .unwrap();
    compiler_package::copy_dependencies(&package);
    let lock = package.join("package.lock");
    let expected = include_bytes!("../../../library/memory/owned-buffer/tests/ranges/package.lock");
    let image = package.join("build/aarch64-apple-darwin/owned-buffer-ranges");
    for compiler in [bootstrap, &self_hosted] {
        succeed(stage_one(compiler, &package, "lock", None));
        assert_eq!(fs::read(&lock).unwrap(), expected);
        succeed(stage_one(compiler, &package, "build", None));
        succeed(bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["check", "--replay-only"]),
        ));
        succeed(bounded_output(&mut Command::new(&image)));
        fs::remove_dir_all(package.join("build")).unwrap();
    }
}

#[test]
fn both_compilers_check_published_owned_buffer_growth() {
    let fixture = Fixture::new();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let self_hosted = fixture.stage_one();
    let compilers = [bootstrap, self_hosted.as_path()];
    let release =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/memory/owned-buffer/inline");
    let author = fixture.0.join("owned-buffer-publisher");
    fs::create_dir(&author).unwrap();
    for name in [
        "package.truss",
        "package.lock",
        "package.proof",
        "inline_owned_buffer.truss",
    ] {
        fs::copy(release.join(name), author.join(name)).unwrap();
    }
    compiler_package::copy_dependencies(&author);
    let proof = author.join("package.proof");
    let published = fs::read(&proof).unwrap();
    assert_eq!(super::package_proof::proof_claim_count(&published), 4);
    let command = |compiler: &Path, operation: &str| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&author)
                .args(["proof", operation]),
        )
    };
    for compiler in compilers {
        succeed(command(compiler, "check"));
    }
    let body = author.join("inline_owned_buffer.truss");
    let source = fs::read_to_string(&body).unwrap();
    for (approved, invalid) in [
        (
            "V.reserve_extra<UInt8>(buffer, input.len, LIMIT)",
            "V.reserve_extra<UInt8>(buffer, 0, LIMIT)",
        ),
        (
            "original: failed.original, reason: failed.reason",
            "original: failed.original, reason: OutOfMemory",
        ),
    ] {
        assert_eq!(source.matches(approved).count(), 1);
        fs::write(&body, source.replace(approved, invalid)).unwrap();
        for compiler in compilers {
            assert_rejected(&command(compiler, "update"), &["extend"]);
            assert_eq!(fs::read(&proof).unwrap(), published);
        }
    }
}

#[test]
fn both_compilers_reject_owned_reservation_reuse_and_private_fields() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let header = r#"
function with_owner(shared: &Buffer.Reservation, owner: Buffer.Reservation) -> UInt8
    imports Buffer = ReservationBuffer
{
    let returned = Buffer.release(owner)
    0
}

function main() -> UInt8 imports Buffer = ReservationBuffer {
    let owner = Buffer.reserve(Buffer.backing(0))
"#;
    let package = prepare_reservation(&fixture, "function main() -> UInt8 { 0 }");
    for (body, c0_error, c1_error) in [
        (
            "let first = owner; let second = owner; 0",
            "uninitialized",
            "uninitialized after a move",
        ),
        (
            "let backing = Buffer.release(owner); if Buffer.length(&owner) == 0 { 0 } else { 1 }",
            "uninitialized",
            "uninitialized after a move",
        ),
        (
            "let first = Buffer.release(owner); let second = Buffer.release(owner); 0",
            "uninitialized",
            "uninitialized after a move",
        ),
        (
            "with_owner(&owner, owner)",
            "while its storage is captured",
            "conflicting borrow",
        ),
        (
            "let reset = Buffer.reserve(owner.backing); 0",
            "opaque representation fields are private",
            "opaque layout or access to a private representation",
        ),
    ] {
        fs::write(package.join("main.truss"), format!("{header}{body}\n}}\n")).unwrap();
        reject(provider_cli(&package, "check", &[]), c0_error);
        reject(stage_one(&compiler, &package, "check", None), c1_error);
    }
}

#[test]
fn both_compilers_reject_bad_scalar_buffer_postconditions() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = prepare_reservation(&fixture, "function main() -> UInt8 { 0 }");
    let provider = package.join(RESERVATION_PROVIDER_PATH);
    let source = fs::read_to_string(&provider).unwrap();
    for (expected, replacement) in [
        (
            "return Read { present: false, value: 0, initialized: used }",
            "return Read { present: false, value: 1, initialized: used }",
        ),
        (
            "    function grow(owner: &mutable Reservation, requested: UnsignedWord) -> Bool {",
            "    function grow(owner: &mutable Reservation, requested: UnsignedWord) -> Bool {\n        if requested > LARGE { return true }",
        ),
    ] {
        assert_eq!(source.matches(expected).count(), 1);
        fs::write(&provider, source.replace(expected, replacement)).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        reject(provider_cli(&package, "check", &[]), "postcondition");
        reject(
            stage_one(&compiler, &package, "check", None),
            "source verification failed",
        );
    }
}

#[test]
fn both_compilers_keep_the_owner_live_during_projected_assignment() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = prepare_reservation(
        &fixture,
        r#"
function main() -> UInt8 imports Buffer = ReservationBuffer {
    let mutable owner = Buffer.reserve(Buffer.backing(0))
    if Buffer.append(&mutable owner, 9) { 0 } else { 1 }
}
"#,
    );
    // Isolate the ownership rules from the bounded buffer model's expression subset.
    let contract =
        package.join("packages/example/reservation-buffer/1.0.0/reservation_buffer.truss");
    let contract_source = fs::read_to_string(&contract).unwrap();
    let model = "    model buffer(16, capacity, length, read, grow, append)\n";
    assert_eq!(contract_source.matches(model).count(), 1);
    fs::write(&contract, contract_source.replace(model, "")).unwrap();
    let provider = package.join(RESERVATION_PROVIDER_PATH);
    let source = fs::read_to_string(&provider).unwrap();
    let signature = "function append(owner: &mutable Reservation, value: UInt8) -> Bool {";
    assert!(source.contains(signature));
    let rewrite = |body: &str| {
        let source = source.replacen(
            signature,
            &format!("{signature}\nlet mutable scratch = reserve(backing(0))\n{body}"),
            1,
        );
        fs::write(&provider, source).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
    };

    for body in [
        "scratch.backing.bytes[0] = if true { let returned = release(scratch); value } else { 0 }",
        "scratch.backing.bytes[if true { let returned = release(scratch); 0 } else { 0 }] = value",
        "scratch.backing.bytes[0] = if true { scratch = reserve(backing(1)); value } else { 0 }",
        "scratch.used = if true { scratch = reserve(backing(1)); 0 } else { 0 }",
        "scratch.used = if true { let returned = release(scratch); 0 } else { 0 }",
        r#"scratch.backing.bytes[0] = if true {
            scratch.backing.bytes[1] = value
            let returned = release(scratch)
            scratch = reserve(returned)
            value
        } else { 0 }"#,
    ] {
        rewrite(body);
        reject(
            provider_cli(&package, "check", &[]),
            "owned value while its storage is captured",
        );
        reject(
            stage_one(&compiler, &package, "check", None),
            "conflicting borrow",
        );
    }

    rewrite(
        r#"
scratch.backing.bytes[0] = if grow(&mutable scratch, LARGE) {
    scratch.backing.bytes[1] = value
    value
} else { 0 }
scratch.used = if true { scratch.capacity = LARGE; 0 } else { 0 }
let returned = release(scratch)
scratch = reserve(returned)
if scratch.backing.bytes[0] != value or scratch.backing.bytes[1] != value
    or scratch.capacity != SMALL { return false }
"#,
    );
    let bootstrap = fixture.0.join("captured-owner-c0");
    succeed(provider_cli(
        &package,
        "build",
        &["-o".as_ref(), bootstrap.as_os_str()],
    ));
    let self_hosted = fixture.0.join("captured-owner-c1");
    succeed(stage_one(&compiler, &package, "build", Some(&self_hosted)));
    for image in [bootstrap, self_hosted] {
        succeed(Command::new(image).output().unwrap());
    }
}

#[test]
fn independent_buffer_model_rejects_bad_success_behavior() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let package = prepare_reservation(&fixture, "function main() -> UInt8 { 0 }");
    succeed(provider_cli(&package, "check", &[]));
    let provider = package.join(RESERVATION_PROVIDER_PATH);
    let source = fs::read_to_string(&provider).unwrap();
    let fields =
        "        backing: Backing,\n        used: UnsignedWord,\n        capacity: UnsignedWord,";
    let reordered =
        "        capacity: UnsignedWord,\n        backing: Backing,\n        used: UnsignedWord,";
    assert_eq!(source.matches(fields).count(), 1);
    fs::write(&provider, source.replace(fields, reordered)).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    succeed(provider_cli(&package, "check", &[]));
    succeed(stage_one(&compiler, &package, "check", None));

    let grow = r#"    function grow(owner: &mutable Reservation, requested: UnsignedWord) -> Bool {
        let used = owner.used
        let capacity = owner.capacity
        if grow_storage(&mutable owner.backing.bytes, used, capacity, requested) == false {
            return false
        }
        if requested > capacity { owner.capacity = LARGE }
        true
    }"#;
    let grow_without_changes = r#"    function grow(owner: &mutable Reservation, requested: UnsignedWord) -> Bool {
        requested <= LARGE
    }"#;
    for (expected, replacement, diagnostic) in [
        (grow, grow_without_changes, "capacity is below the request"),
        (
            "destination[i] = source[i]",
            "destination[i] = 0",
            "grow changes an initialized byte",
        ),
        (
            "return Read { present: false, value: 0, initialized: used }",
            "return Read { present: false, value: 0, initialized: 0 }",
            "read extent differs from observed length",
        ),
        (
            "owner.backing.bytes[used] = value",
            "owner.backing.bytes[used] = 0",
            "append does not store the supplied byte",
        ),
    ] {
        assert_eq!(source.matches(expected).count(), 1);
        fs::write(&provider, source.replace(expected, replacement)).unwrap();
        succeed(provider_cli(&package, "lock", &[]));
        reject(provider_cli(&package, "check", &[]), diagnostic);
    }
}

#[test]
fn both_compilers_keep_borrow_arguments_live_until_the_call() {
    let fixture = Fixture::new();
    let compiler = fixture.stage_one();
    let source = r#"
function observe(owner: &Buffer.Reservation, value: UInt8) -> UInt8
    imports Buffer = ReservationBuffer
    effects { read(owner) }
{
    if Buffer.capacity(&owner) == 8 { value } else { 1 }
}

function main() -> UInt8 imports Buffer = ReservationBuffer {
    let mutable owner = Buffer.reserve(Buffer.backing(0))
    observe(&owner, ARGUMENT)
}
"#;
    let package = prepare_reservation(&fixture, &source.replace("ARGUMENT", "observe(&owner, 0)"));
    succeed(provider_cli(&package, "check", &[]));
    succeed(stage_one(&compiler, &package, "check", None));

    for argument in [
        "if true { owner = Buffer.reserve(Buffer.backing(1)); 0 } else { 1 }",
        r#"if true {
            let value = observe(&owner, 0)
            let backing = Buffer.release(owner)
            owner = Buffer.reserve(backing)
            value
        } else { 1 }"#,
    ] {
        fs::write(
            package.join("main.truss"),
            source.replace("ARGUMENT", argument),
        )
        .unwrap();
        reject(
            provider_cli(&package, "check", &[]),
            "while its storage is captured",
        );
        reject(
            stage_one(&compiler, &package, "check", None),
            "conflicting borrow",
        );
    }
}

fn reject(output: Output, expected: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && stderr.contains(expected),
        "expected {expected:?} in {stderr}"
    );
}

#[test]
fn both_compilers_check_opaque_resources_with_two_storage_fields() {
    let fixture = Fixture::new();
    let stage = fixture.stage_one();
    let package = fixture.0.join("resource-pair");
    let contract = package.join("packages/example/pair/1.0.0");
    let provider = package.join("packages/example/inline-pair/1.0.0");
    fs::create_dir_all(&contract).unwrap();
    fs::create_dir_all(&provider).unwrap();
    fs::write(
        contract.join("package.truss"),
        "package \"example/pair\" {}",
    )
    .unwrap();
    fs::write(
        provider.join("package.truss"),
        "package \"example/inline-pair\" {}",
    )
    .unwrap();
    fs::write(
        package.join("package.truss"),
        r#"package "resource-pair" {
        requires Pair from "example/pair" version "1.0.0"
        bind Pair to provider "example/inline-pair" version "1.0.0"
    }"#,
    )
    .unwrap();
    fs::write(contract.join("module.truss"), r#"enum Transfer { Kept(PairState, UInt64) }
    contract Pair {
        opaque resource type PairState
        model predicate vacant(state: &PairState) { abstract }
        model predicate lengths_preserved(next: &PairState, before: &PairState, marker: UInt64) { abstract }
        function repack(state: PairState) -> Transfer
            ensures match result { Kept(next, marker) => lengths_preserved(next, old(state), marker) }
            terminates
        function transfer(state: PairState) -> Transfer
            requires vacant(state)
            ensures match result { Kept(next, marker) => vacant(next) and lengths_preserved(next, old(state), marker) }
            terminates
        function pack(left: Storage<UInt64>, right: Storage<UInt64>) -> PairState
            requires left.len == 0 and right.len == 0
            ensures vacant(result)
            terminates
        function inspect(state: &PairState) -> UInt64 effects { read(state) }
            requires vacant(state) ensures result == 0 terminates
        function close(state: PairState) -> () effects { host_io }
    }"#).unwrap();
    let implementation = r#"implementation InlinePair of Pair {
        representation PairState { left: Storage<UInt64>, right: Storage<UInt64> }
        model predicate vacant(state: &PairState) { state.left.len == 0 and state.right.len == 0 }
        function pack(left: Storage<UInt64>, right: Storage<UInt64>) -> PairState {
            PairState { left: left, right: right }
        }
        model predicate lengths_preserved(next: &PairState, before: &PairState, marker: UInt64) {
            next.left.len == before.left.len and next.right.len == before.right.len and marker == 19
        }
        function repack(state: PairState) -> Transfer {
            let left = state.left
            let right = state.right
            Kept(PairState { left: left, right: right }, 19)
        }
        function transfer(state: PairState) -> Transfer { Kept(state, 19) }
        private function size(values: &Slice<UInt64>) -> UInt64 effects { read(values) }
            ensures result == values.len terminates { values.len }
        function inspect(state: &PairState) -> UInt64 {
            size(&state.left) + size(&state.right)
        }
        private function inspect_while_releasing(view: &Slice<UInt64>, owner: Storage<UInt64>) -> ()
            effects { read(view), host_io }
        {
            release_storage(owner)
            let count = view.len
        }
        function close(state: PairState) -> () {
            release_storage(state.left)
            release_storage(state.right)
        }
    }"#;
    let implementation_path = provider.join("module.truss");
    fs::write(&implementation_path, implementation).unwrap();
    let entry = package.join("main.truss");
    let source = r#"
function main() -> UInt8 imports P = Pair effects { host_io } {
    let left = match allocate<UInt64>(1) { Success(owner) => owner, Error(_) => { return 1 }, }
    let right = match allocate<UInt64>(2) {
        Success(owner) => owner, Error(_) => { release_storage(left); return 2 },
    }
    let state = P.pack(left, right)
    let transferred = match P.transfer(state) { Kept(next, _) => next }
    let count = P.inspect(&transferred)
    P.close(transferred)
    if count == 0 { 0 } else { 3 }
}"#;
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/resource-pair"),
        )));
        for replacement in [
            "P.close(transferred); P.close(transferred)",
            "P.close(state)",
            "()",
        ] {
            fs::write(&entry, source.replace("P.close(transferred)", replacement)).unwrap();
            assert_rejected(
                &invoke(&["check"]),
                &[
                    "released",
                    "resource",
                    "moved",
                    "after a move",
                    "uninitialized",
                ],
            );
        }
        fs::write(&entry, source).unwrap();
        for invalid in [
            implementation.replace(
                "Kept(PairState { left: left, right: right }, 19)",
                "Kept(PairState { left: right, right: left }, 19)",
            ),
            implementation.replace("Kept(state, 19)", "Kept(state, 20)"),
            implementation.replace(
                "release_storage(state.left)",
                "inspect_while_releasing(&state.left, state.left)",
            ),
            implementation.replace(
                "release_storage(state.right)",
                "release_storage(state.left)",
            ),
            implementation.replace("release_storage(state.right)", "()"),
            implementation.replace(
                "release_storage(state.left)\n            release_storage(state.right)",
                "consume(state)",
            ),
            implementation.replace(
                "size(&state.left) + size(&state.right)",
                "let stolen = state.left; release_storage(stolen); 0",
            ),
        ] {
            fs::write(&implementation_path, invalid).unwrap();
            succeed(invoke(&["lock"]));
            assert_rejected(&invoke(&["check"]), &[]);
        }
        fs::write(&implementation_path, implementation).unwrap();
        succeed(invoke(&["lock"]));
    }
}
