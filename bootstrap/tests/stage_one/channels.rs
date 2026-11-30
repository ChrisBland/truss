use super::*;

#[test]
fn both_compilers_check_ring_guards_and_position_updates() {
    check_ring_law(
        "ring-law",
        None,
        include_str!("../fixtures/channel-ring/main.truss"),
        &[
            (
                "if next == slots { head == 0 }",
                "if next == slots { head == 1 }",
            ),
            ("    sender_closed and head == tail", "    head == tail"),
            (
                "    let next = tail + 1\n    if next == slots { 0 }",
                "    let next = tail\n    if next == slots { 0 }",
            ),
        ],
    );
}

#[test]
fn both_compilers_check_owner_count_conservation_over_ring_histories() {
    check_ring_law(
        "ring-history",
        None,
        include_str!("../fixtures/channel-ring/history.truss"),
        &[
            ("used = used + 1", "used = used + 2"),
            ("sent = sent + 1", "sent = sent + 0"),
            ("received = received + 1", "received = received + 2"),
        ],
    );
}

#[test]
fn both_compilers_check_fifo_batches_at_ring_wrap() {
    check_ring_law(
        "ring-batch",
        Some(
            r#"package "ring-batch" {
            requires Bytes from "truss/memory/bytes" version "1.0.0"
            bind Bytes to provider "truss/memory/bytes/inline" version "1.0.0"
        }"#,
        ),
        FIFO_BATCH_SOURCE,
        &[
            (
                "B.copy(&mutable ring[0..remaining], 0, input, first, remaining)",
                "B.copy(&mutable ring[0..remaining], 0, input, 0, remaining)",
            ),
            (
                "B.copy(&mutable output[first..input.len], 0, ring, 0, remaining)",
                "B.copy(&mutable output[first..input.len], 0, ring, 1, remaining)",
            ),
        ],
    );
}

const FIFO_BATCH_SOURCE: &str = include_str!("../fixtures/channel-ring/fifo-batch.truss");

fn fifo_native_helpers() -> &'static str {
    let start = FIFO_BATCH_SOURCE.find("function drain_closed(").unwrap();
    let end = FIFO_BATCH_SOURCE.find("function main()").unwrap();
    &FIFO_BATCH_SOURCE[start..end]
}

#[test]
fn both_compilers_preserve_a_resident_byte_across_later_publication() {
    let geometry = include_str!("../fixtures/channel-ring/main.truss");
    let (next_index, _) = geometry.split_once("function is_full(").unwrap();
    let native = fifo_native_helpers();
    let law = include_str!("../fixtures/channel-ring/resident.truss");
    let source = format!("{next_index}{native}{law}");
    check_ring_law(
        "ring-resident",
        None,
        &source,
        &[
            ("and offset < used", "and offset <= used"),
            ("        ring[tail] = value", "        ring[watch] = value"),
            ("    ring[head]\n}", "    ring[0]\n}"),
        ],
    );
}

#[test]
fn both_compilers_follow_a_resident_byte_through_mixed_ring_offers() {
    let geometry = include_str!("../fixtures/channel-ring/main.truss");
    let (positions, _) = geometry.split_once("function is_empty(").unwrap();
    let resident = include_str!("../fixtures/channel-ring/resident.truss");
    let (_, resident) = resident.split_once("function put_at_tail(").unwrap();
    let (resident, _) = resident.split_once("function advance_linear(").unwrap();
    let law = include_str!("../fixtures/channel-ring/mixed-resident.truss");
    let source = format!("{positions}function put_at_tail({resident}{law}");
    check_ring_law(
        "ring-mixed-resident",
        None,
        &source,
        &[
            (
                "ring = put_at_tail(ring, tail, watch, action.value, prior)",
                "ring[watch] = action.value",
            ),
            (
                "received = received + 1\n        } else if action.kind == 2",
                "received = received + 2\n        } else if action.kind == 2",
            ),
            ("if remaining == 0 {", "if remaining <= 1 {"),
            (
                "remaining + following + 1 < slots {",
                "remaining + following + 1 <= slots {",
            ),
        ],
    );
}

#[test]
fn both_compilers_check_one_selected_send_from_an_empty_ring() {
    let geometry = include_str!("../fixtures/channel-ring/main.truss");
    let (next, _) = geometry.split_once("function is_full(").unwrap();
    let resident = include_str!("../fixtures/channel-ring/resident.truss");
    let (_, resident) = resident.split_once("function put_at_tail(").unwrap();
    let (resident, _) = resident.split_once("function advance_linear(").unwrap();
    let mixed = include_str!("../fixtures/channel-ring/mixed-resident.truss");
    let (model, _) = mixed.split_once("function live_geometry(").unwrap();
    let (_, close) = mixed.split_once("function close_open_sender(").unwrap();
    let (close, _) = close.split_once("function apply_native_offer(").unwrap();
    let (_, discard) = mixed.split_once("function discard_after_close(").unwrap();
    let (discard, _) = discard.split_once("function native_follow(").unwrap();
    let (_, seed) = mixed.split_once("function seed_ring(").unwrap();
    let (seed, _) = seed.split_once("function wrapping_receiver(").unwrap();
    let law = include_str!("../fixtures/channel-ring/selected-offer.truss");
    let source = format!(
        "{next}function put_at_tail({resident}{model}function close_open_sender({close}\
         function discard_after_close({discard}function seed_ring({seed}{law}"
    );
    check_ring_law(
        "ring-selected-offer",
        None,
        &source,
        &[
            (
                "let written = place_offered_byte(input, tail, prior)",
                "let written = place_offered_byte(input, tail, 0)",
            ),
            (
                "received = received + 1\n        } else if offer.kind == 2",
                "received = received + 0\n        } else if offer.kind == 2",
            ),
            ("let total = before_received + count", "let total = count"),
            (
                "closed == false and used + 1 < slots {",
                "closed == false and used + 1 <= slots {",
            ),
        ],
    );
}

#[test]
fn both_compilers_check_stale_channel_observation_bounds() {
    let geometry = include_str!("../fixtures/channel-ring/main.truss");
    let (_, guards) = geometry.split_once("function is_full(").unwrap();
    let (guards, _) = guards.split_once("function may_reclaim(").unwrap();
    let law = include_str!("../fixtures/channel-ring/stale-observation.truss");
    let source = format!("function is_full({guards}{law}");
    check_ring_law(
        "ring-stale-observation",
        None,
        &source,
        &[
            (
                "requires published - previous_head < slots and published < 18446744073709551615",
                "requires published < 18446744073709551615",
            ),
            (
                "if sample.generation < seen_tail or sample.generation > published { return Error(2) }",
                "if sample.generation > published { return Error(2) }",
            ),
            (
                "if physical_receive_empty(head, slots, observed_tail - received) == false {",
                "if received <= observed_tail {",
            ),
            (
                "    requires if closed_seen { observed_tail == published } else { true }\n",
                "",
            ),
        ],
    );
}

fn staged_owner_source(law: &str) -> String {
    let geometry = include_str!("../fixtures/channel-ring/main.truss");
    let (_, guards) = geometry.split_once("function is_full(").unwrap();
    let (guards, _) = guards.split_once("function may_reclaim(").unwrap();
    let observations = include_str!("../fixtures/channel-ring/stale-observation.truss");
    let (positions, later) = observations
        .split_once("function closed_and_drained(")
        .unwrap();
    let (_, polls) = later.split_once("record ObservedSend").unwrap();
    let (polls, _) = polls.split_once("function send_observation_step(").unwrap();
    let (payload, _) = CHANNEL_CASE.split_once("record Producer").unwrap();
    let (_, allocation) = CHANNEL_CASE.split_once("external function map(").unwrap();
    let (allocation, _) = allocation.split_once("function ignore(").unwrap();
    let (_, cleanup) = CHANNEL_CASE.split_once("function reclaim(").unwrap();
    let (cleanup, _) = cleanup.split_once("function produce(").unwrap();
    let (_, native) = CHANNEL_CASE.split_once("function expect_send(").unwrap();
    let (native, _) = native.split_once("function overflow(").unwrap();
    format!(
        "function is_full({guards}{positions}record ObservedSend{polls}{payload}external function map({allocation}\
         function reclaim({cleanup}function expect_send({native}{law}"
    )
}

#[test]
fn both_compilers_check_owner_counts_through_staged_channel_transfers() {
    let law = include_str!("../fixtures/channel-ring/staged-owners.truss");
    let source = staged_owner_source(law);
    check_ring_law_with_host(
        "ring-staged-owners",
        None,
        &source,
        &[
            (
                "queued: state.queued, rejected: state.rejected, producer: 1, reserved: 1,",
                "queued: state.queued + 1, rejected: state.rejected, producer: 1, reserved: 1,",
            ),
            (
                "let next = Inventory { offered: state.offered, received: state.received,\n            queued: state.queued, rejected: state.rejected, producer: state.producer, reserved: state.reserved, copied: 1 }",
                "let next = Inventory { offered: state.offered, received: state.received + 1,\n            queued: state.queued, rejected: state.rejected, producer: state.producer, reserved: state.reserved, copied: 1 }",
            ),
            (
                "next.reserved = 1\n            code = 1",
                "next.reserved = 1\n            code = 3",
            ),
            (
                "state.copied != 0 or sampled < state.seen_tail or sampled > state.published",
                "state.copied != 0 or sampled < state.seen_tail",
            ),
            (
                "output[cursor] = code\n                proof { assert output[cursor] == code }",
                "output[cursor] = 0\n                proof { assert output[cursor] == code }",
            ),
        ],
        true,
    );
}

#[test]
fn both_compilers_conserve_one_selected_occurrence_in_staged_channel_history() {
    let staged = include_str!("../fixtures/channel-ring/staged-owners.truss");
    let selected = include_str!("../fixtures/channel-ring/staged-occurrence.truss");
    let (core, driver) = staged
        .split_once("function watched_native_schedule(")
        .unwrap();
    let selected_native = "and selected_cases(&sample) and sequential()";
    assert_eq!(driver.matches("and sequential()").count(), 1);
    let driver = driver.replace("and sequential()", selected_native);
    let stale = "balances(&sample, 2, Inventory { offered: 3, received: 2, queued: 0, rejected: 1, producer: 0, reserved: 0, copied: 0 })";
    assert_eq!(driver.matches(stale).count(), 1);
    let stale_selected = format!(
        "let second = SelectedOccurrence {{ producer: 0, queued: 0, rejected: 0, received: 1, delivered_at: 2, publication_rank: 1 }}\n    {stale} and selected_case(&sample, 7, second)"
    );
    let driver = driver.replace(stale, &stale_selected);
    let source = staged_owner_source(&format!(
        "{core}{selected}\nfunction watched_native_schedule({driver}"
    ));
    check_ring_law_with_host(
        "ring-staged-occurrence",
        None,
        &source,
        &[
            (
                "delivered_at: accepted + 1, publication_rank: published",
                "delivered_at: accepted, publication_rank: published",
            ),
            (
                "producer: 0, queued: 0, rejected: 0, received: 1, delivered_at: accepted + 1",
                "producer: 0, queued: 1, rejected: 0, received: 1, delivered_at: accepted + 1",
            ),
            (
                "        } else if event == 5 {\n            if remaining == 0 {",
                "        } else if event == 4 {\n            if remaining == 0 {",
            ),
            (
                "        if event == 2 {\n            proof { assert events[cursor] == 2 }",
                "        if event == 1 {\n            proof { assert events[cursor] == 2 }",
            ),
        ],
        true,
    );
}

#[test]
fn both_compilers_check_single_reclamation_after_closed_ring_drain() {
    let native = fifo_native_helpers();
    let law = include_str!("../fixtures/channel-ring/reclaim.truss");
    let source = format!("{native}{law}");
    check_ring_law(
        "ring-reclaim",
        None,
        &source,
        &[
            ("action == 3 and used == 0", "action == 3"),
            (
                "received: pending, releases: 1",
                "received: pending, releases: 2",
            ),
            ("used = used - 1", "used = used - 2"),
        ],
    );
}

fn check_ring_law(name: &str, manifest: Option<&str>, source: &str, mutations: &[(&str, &str)]) {
    check_ring_law_with_host(name, manifest, source, mutations, false);
}

fn check_ring_law_with_host(
    name: &str,
    manifest: Option<&str>,
    source: &str,
    mutations: &[(&str, &str)],
    verify_host: bool,
) {
    let fixture = Fixture::new();
    let package = fixture.0.join(name);
    fs::create_dir(&package).unwrap();
    let basic = format!("package \"{name}\" {{}}\n");
    fs::write(package.join("package.truss"), manifest.unwrap_or(&basic)).unwrap();
    if manifest.is_some() {
        compiler_package::copy_dependencies(&package);
    }
    let entry = package.join("main.truss");
    fs::write(&entry, source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let stage_one = fixture.stage_one();
    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    for compiler in [bootstrap, stage_one.as_path()] {
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin").join(name);
        succeed(bounded_output(&mut Command::new(&image)));
        if verify_host && compiler == stage_one.as_path() {
            let report = succeed(bounded_output(
                Command::new(bootstrap)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(["verify", "--image"])
                    .arg(&image)
                    .arg("--host"),
            ));
            let report = String::from_utf8(report).unwrap();
            for operation in [
                "try_send",
                "try_receive",
                "request_receiver_close",
                "memory_unmap",
            ] {
                assert!(report.contains(operation), "missing {operation}: {report}");
            }
            assert!(report.contains("scope exact typed slot copies, guards, result owners"));
        }

        for &(correct, altered) in mutations {
            let changed = source.replacen(correct, altered, 1);
            assert_ne!(changed, source);
            fs::write(&entry, changed).unwrap();
            let rejected = run(compiler, &["check"]);
            let diagnostic = String::from_utf8_lossy(&rejected.stderr);
            assert!(
                !rejected.status.success()
                    && diagnostic.contains("source verification failed")
                    && !diagnostic.contains("budget"),
                "{} accepted or misdiagnosed {altered}: {rejected:?}",
                compiler.display()
            );
        }
        fs::write(&entry, source).unwrap();
    }
}

const CHANNEL_CASE: &str = r#"
record Body { bytes: ByteRegion }
record Parcel { body: Body, label: UInt8 }
record Producer { sender: Sender<Parcel>, parcel: Parcel }
record Receipt { receiver: Receiver<Parcel>, parcel: Option<Parcel> }

external function map(capacity: UnsignedWord) -> ByteRegion effects { host_io } = "memory_map"
external function unmap(bytes: ByteRegion) -> () effects { host_io } = "memory_unmap"

function put(bytes: &mutable Slice<UInt8>, value: UInt8) -> () effects { write(bytes) } {
    bytes[0] = value
}
function get(bytes: &Slice<UInt8>) -> UInt8 effects { read(bytes) } { bytes[0] }
function make(value: UInt8) -> Parcel effects { host_io } {
    let mutable bytes = map(1)
    if bytes.len == 1 { put(&mutable bytes, value) }
    Parcel { body: Body { bytes: bytes }, label: value }
}
function dispose(parcel: Parcel) -> () effects { host_io } { unmap(parcel.body.bytes) }
function checked(parcel: Parcel, expected: UInt8) -> Bool effects { host_io } {
    let owner = parcel.body.bytes
    let valid = parcel.label == expected and owner.len == 1 and get(&owner) == expected
    unmap(owner)
    valid
}
function ignore(result: Option<Parcel>) -> Bool effects { host_io } {
    match result {
        Some(parcel) => { dispose(parcel); false },
        None => true,
    }
}
function reclaim(receiver: Receiver<Parcel>) -> Bool effects { host_io } {
    match try_close_receiver(receiver) {
        ReceiverClosed => true,
        ReceiverBusy(kept) => { let drained = drain(kept); false },
    }
}
function drain(receiver: Receiver<Parcel>) -> Bool effects { host_io } {
    while true {
        match try_receive(receiver) {
            Received(parcel) => dispose(parcel),
            Empty => {},
            Closed => { return reclaim(receiver) },
        }
    }
    reclaim(receiver)
}

function produce(data: Producer) -> Option<Parcel> terminates {
    let sender = data.sender
    defer close_sender(sender)
    match try_send(sender, data.parcel) {
        Sent => None,
        SendFull(returned) => Some(returned),
        SendClosed(returned) => Some(returned),
    }
}

function preserve_rejected(sender: Sender<Parcel>, original: ByteRegion) -> Option<ByteRegion> terminates {
    defer close_sender(sender)
    match try_send(sender, Parcel { body: Body { bytes: original }, label: 42 }) {
        Sent => None,
        SendFull(returned) => {
            let bytes = returned.body.bytes
            proof { assert same_bytes(bytes, 0, old(original), 0, old(original.len)) }
            Some(bytes)
        },
        SendClosed(returned) => {
            let bytes = returned.body.bytes
            proof { assert same_bytes(bytes, 0, old(original), 0, old(original.len)) }
            Some(bytes)
        },
    }
}

function wait_packet(receiver: Receiver<Parcel>) -> Receipt {
    while true {
        match try_receive(receiver) {
            Received(parcel) => { return Receipt { receiver: receiver, parcel: Some(parcel) } },
            Empty => {},
            Closed => { return Receipt { receiver: receiver, parcel: None } },
        }
    }
    Receipt { receiver: receiver, parcel: None }
}

function threaded() -> Bool effects { host_io } {
    let pair = match channel<Parcel>(1) {
        Success(value) => value,
        Error(_) => { return false },
    }
    let receiver = pair.receiver
    let task = match spawn(produce, Producer { sender: pair.sender, parcel: make(225) }) {
        Success(handle) => handle,
        Error(work) => {
            let disposed = ignore(produce(work))
            let drained = drain(receiver)
            return false
        },
    }
    let actual = wait_packet(receiver)
    let rejected = ignore(join(task))
    let ok = match actual.parcel {
        Some(parcel) => checked(parcel, 225),
        None => false,
    }
    let drained = drain(actual.receiver)
    rejected and ok and drained
}

function expect_send(outcome: SendResult<Parcel>, tag: UInt8, value: UInt8) -> Bool effects { host_io } {
    match outcome {
        Sent => tag == 0,
        SendFull(parcel) => { let valid = checked(parcel, value); tag == 1 and valid },
        SendClosed(parcel) => { let valid = checked(parcel, value); tag == 2 and valid },
    }
}

record Probe { receiver: Receiver<Parcel>, empty: Bool }

function probe(receiver: Receiver<Parcel>) -> Probe effects { host_io } {
    let empty = match try_receive(receiver) {
        Empty => true,
        Closed => false,
        Received(parcel) => { dispose(parcel); false },
    }
    Probe { receiver: receiver, empty: empty }
}

function sequential() -> Bool effects { host_io } {
    let pair = match channel<Parcel>(1) {
        Success(value) => value,
        Error(_) => { return false },
    }
    let sender = pair.sender
    let live_receiver = match try_close_receiver(pair.receiver) {
        ReceiverBusy(receiver) => receiver,
        ReceiverClosed => { close_sender(sender); return false },
    }
    let start = probe(live_receiver)
    let initially_empty = start.empty
    let receiver = start.receiver
    let first = expect_send(try_send(((sender)), make(51)), 0, 51)
    let full = expect_send(try_send(sender, make(68)), 1, 68)
    request_receiver_close((receiver),)
    let denied = expect_send(try_send(sender, make(77)), 2, 77)
    close_sender(sender)
    let retained = match try_close_receiver(receiver) {
        ReceiverBusy(value) => value,
        ReceiverClosed => { return false },
    }
    let delivered = match try_receive(((retained)),) {
        Received(parcel) => checked(parcel, 51),
        Empty => false,
        Closed => false,
    }
    let drained = drain(retained)
    initially_empty and first and full and denied and delivered and drained
}

function overflow() -> Bool effects { host_io } {
    match channel<Parcel>(18446744073709551615) {
        Error(error) => match error { SizeOverflow => true, OutOfMemory => false },
        Success(pair) => { close_sender(pair.sender); let drained = drain(pair.receiver); false },
    }
}

function zero_capacity() -> Bool effects { host_io } {
    let pair = match channel<Parcel>(0) {
        Success(value) => value,
        Error(_) => { return false },
    }
    let sender = pair.sender
    let rejected = expect_send(try_send(sender, make(19)), 1, 19)
    close_sender(sender)
    let closed = drain(pair.receiver)
    rejected and closed
}

function send_word(result: SendResult<UInt16>) -> Bool {
    match result { Sent => true, SendFull(_) => false, SendClosed(_) => false }
}

function receive_word(result: ReceiveResult<UInt16>, expected: UInt16) -> Bool {
    match result { Received(word) => word == expected, Empty => false, Closed => false }
}

function close_word(receiver: Receiver<UInt16>) -> Bool effects { host_io } {
    match try_close_receiver(receiver) {
        ReceiverClosed => true,
        ReceiverBusy(retained) => {
            let unused = try_receive(retained)
            close_word(retained)
        },
    }
}

function wrapping_slots() -> Bool effects { host_io } {
    let pair = match channel<UInt16>(2) {
        Success(value) => value,
        Error(_) => { return false },
    }
    let sender = pair.sender
    let receiver = pair.receiver
    let sent_a = send_word(try_send(sender, 901))
    let sent_b = send_word(try_send(sender, 902))
    let received_a = receive_word(try_receive(receiver), 901)
    let sent_c = send_word(try_send(sender, 903))
    let received_b = receive_word(try_receive(receiver), 902)
    close_sender(sender)
    let received_c = receive_word(try_receive(receiver), 903)
    let ended = match try_receive(receiver) { Closed => true, Empty => false, Received(_) => false }
    let reclaimed = close_word(receiver)
    sent_a and sent_b and received_a and sent_c and received_b and received_c and ended and reclaimed
}

function main() -> UInt8 effects { host_io } {
    if sequential() == false { return 1 }
    if threaded() == false { return 2 }
    if overflow() == false { return 3 }
    if zero_capacity() == false or wrapping_slots() == false { return 4 }
    0
}
"#;

#[test]
fn both_compilers_preserve_owned_channel_payloads_and_enforce_endpoint_liveness() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("channel-case");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"channel-case\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, CHANNEL_CASE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let command = |compiler: &Path, args: &[&str]| {
        Command::new(compiler)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .args(args)
            .output()
            .unwrap()
    };
    let image = package.join("build/aarch64-apple-darwin/channel-case");
    for compiler in compilers {
        succeed(command(compiler, &["build"]));
        succeed(command(compiler, &["check", "--replay-only"]));
        for _ in 0..16 {
            succeed(Command::new(&image).output().unwrap());
        }
        if compiler == stage_one {
            let report = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            assert!(
                report.contains("scope channel allocation extent"),
                "{report}"
            );
        }
        fs::remove_dir_all(package.join("build")).unwrap();
    }

    for (before, after, diagnostic) in [
        (
            "    close_sender(sender)\n    let retained",
            "    close_sender(sender)\n    close_sender(sender)\n    let retained",
            ["may be uninitialized", "uninitialized"],
        ),
        (
            "SendFull(returned) => Some(returned),",
            "SendFull(_) => None,",
            ["cannot discard an owned resource", "owned resource"],
        ),
        (
            "ReceiverBusy(value) => value,",
            "ReceiverBusy(_) => { return false },",
            ["cannot discard an owned resource", "owned resource"],
        ),
        (
            "try_send(((sender)), make(51))",
            "try_send(((receiver)), make(51))",
            ["try_send requires a sender", "invalid bounded channel"],
        ),
        (
            "try_send(((sender)), make(51))",
            "try_send(((sender)), if true { close_sender(sender); make(51) } else { make(51) })",
            ["may be uninitialized", "uninitialized"],
        ),
        (
            "try_send(((sender)), make(51))",
            "try_send(((pair.sender)), make(51))",
            [
                "try_send requires a named sender",
                "invalid bounded channel",
            ],
        ),
    ] {
        assert!(CHANNEL_CASE.contains(before), "{before}");
        fs::write(&entry, CHANNEL_CASE.replacen(before, after, 1)).unwrap();
        for (compiler, diagnostic) in compilers.into_iter().zip(diagnostic) {
            let result = command(compiler, &["check"]);
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(
                !result.status.success() && error.contains(diagnostic),
                "{error}"
            );
        }
    }

    for declaration in [
        "record Sender { value: UInt64 }",
        "enum Receiver { Ready }",
        "function try_send(value: UInt64) -> UInt64 { value }",
        "const Channel: UInt64 = 1",
    ] {
        fs::write(
            &entry,
            format!("{declaration}\nfunction main() -> UInt8 {{ 0 }}\n"),
        )
        .unwrap();
        for compiler in compilers {
            let rejected = command(compiler, &["check"]);
            assert!(
                !rejected.status.success(),
                "{} accepted a reserved channel declaration: {declaration}",
                compiler.display()
            );
        }
    }
}

const CHANNEL_HOST_CASE: &str = r#"
record Pair { left: UInt16, right: UInt16 }

function cleanup(receiver: Receiver<Pair>) -> UInt8 effects { host_io } {
    match try_close_receiver(receiver) {
        ReceiverClosed => 0,
        ReceiverBusy(retained) => cleanup(retained),
    }
}

function main() -> UInt8 effects { host_io } {
    let pair = match channel<Pair>(1) {
        Success(value) => value,
        Error(_) => { return 1 },
    }
    close_sender(pair.sender)
    cleanup(pair.receiver)
}
"#;

#[test]
fn linked_channel_adapters_check_extent_and_sender_closure_before_reclaiming() {
    let fixture = Fixture::new();
    let stage_one = fixture.build_stage_one_with_sources();
    let package = fixture.0.join("channel-host");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"channel-host\" {}\n",
    )
    .unwrap();
    fs::write(package.join("main.truss"), CHANNEL_HOST_CASE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let image = package.join("build/aarch64-apple-darwin/channel-host");
    let build = |compiler: &Path| {
        succeed(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg("build")
                .output()
                .unwrap(),
        );
    };
    let verify = || {
        provider_cli(
            &package,
            "verify",
            &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
        )
    };
    build(&stage_one);
    succeed(Command::new(&image).output().unwrap());
    let report = String::from_utf8(succeed(verify())).unwrap();
    for scope in [
        "verified 2 linked host ABI adapters",
        "channel allocation extent and typed receiver reclamation",
        "darwin.libSystem.mmap.zeroed-private-byte-region.v1",
        "darwin.libSystem.munmap.owned-byte-region.v1",
    ] {
        assert!(report.contains(scope), "{report}");
    }
    fs::remove_dir_all(package.join("build")).unwrap();

    let compiler_tree = fixture.0.join("compiler");
    let encoder = compiler_tree.join("channels_native.truss");
    let original = fs::read_to_string(&encoder).unwrap();
    let changed = original.replace(
        "sender_live, busy, A64_CBZ + 14",
        "sender_live, busy, A64_CBNZ + 14",
    );
    assert_ne!(changed, original);
    fs::write(&encoder, changed).unwrap();
    let changed_compiler = fixture.0.join("changed-channel-compiler");
    fixture.bootstrap(&compiler_tree, &changed_compiler);
    build(&changed_compiler);
    let result = verify();
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("linked host adapter differs"),
        "{result:?}"
    );
}
