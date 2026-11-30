use super::*;

#[test]
fn both_compilers_resolve_long_concrete_generic_body_chains() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("generic-body-chain");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"generic-body-chain\" {}\n",
    )
    .unwrap();
    let mut source = String::new();
    for index in 0..4096 {
        source.push_str(&format!(
            "record G{index}<Element> {{ value: G{}<Element> }}\n",
            index + 1,
        ));
    }
    source.push_str(
        "record G4096<Element> { value: Element }\n\
         function keep(value: G0<UInt64>) -> G0<UInt64> { value }\n\
         function marker() -> UInt8 ensures result == 0 { 0 }\n\
         function main() -> UInt8 {\n\
         let leaf: G4096<UInt64> = G4096 { value: 37 }\n\
         if leaf.value != 37 { return 1 }\nmarker()\n}\n",
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        for args in [vec!["build"], vec!["check", "--replay-only"]] {
            succeed(bounded_output(
                Command::new(compiler).current_dir(&package).args(args),
            ));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/generic-body-chain"),
        )));
    }
    for recursive in [
        "record Cycle<Element> { value: Cycle<Element> }\n",
        "record Cycle<Element> { value: Cycle<Option<Element>> }\n",
        "record Cycle<Element> { value: Other<Element> }\n\
         record Other<Element> { value: Cycle<Element> }\n",
    ] {
        fs::write(
            &entry,
            format!(
                "{recursive}function use(value: Cycle<UInt64>) -> UInt8 {{ 0 }}\n\
                 function main() -> UInt8 {{ 0 }}\n"
            ),
        )
        .unwrap();
        for compiler in compilers {
            let rejected =
                bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
            assert_rejected(&rejected, &["recursive", "layout"]);
        }
    }
}

#[test]
fn both_compilers_use_source_sized_type_continuations() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("deep-types");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), "package \"deep-types\" {}\n").unwrap();
    let nest = |leaf: &str| format!("{}{}{}", "Phantom<".repeat(512), leaf, ">".repeat(512));
    let concrete = nest("UInt64");
    let generic = nest("Element");
    let field = format!("{}UInt64{}", "Phantom<".repeat(4096), ">".repeat(4096));
    // Every instantiation occupies one word. This exercises syntax depth
    // independently of the existing by-value ABI and generic arity rules.
    let source = format!(
        "record Phantom<Element> {{ value: UInt64 }}\n\
         record Wrapped {{ value: {field} }}\n\
         function keep_wrapped(value: Wrapped) -> Wrapped {{ value }}\n\
         function marker() -> UInt8 ensures result == 0 {{ 0 }}\n\
         function read(value: {concrete}) -> UInt64 {{ value.value }}\n\
         function generic_read<Element>(value: {generic}) -> UInt64 {{ value.value }}\n\
         function main() -> UInt8 {{\n\
         let value: {concrete} = Phantom {{ value: 37 }}\n\
         if read(value) != 37 {{ return 1 }}\n\
         if generic_read<UInt64>(value) != 37 {{ return 2 }}\n\
         let wrapped: Wrapped = Wrapped {{ value: Phantom {{ value: 53 }} }}\n\
         if keep_wrapped(wrapped).value.value != 53 {{ return 3 }}\nmarker()\n}}\n"
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        for args in [vec!["build"], vec!["check", "--replay-only"]] {
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            ));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/deep-types"),
        )));
    }
    fs::write(
        &entry,
        source.replace(&generic, &generic[..generic.len() - 1]),
    )
    .unwrap();
    for compiler in compilers {
        let invalid = bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .arg("check"),
        );
        assert_rejected(&invalid, &["expected", "invalid", "generic"]);
    }
}

#[test]
fn both_compilers_scale_constant_syntax_and_keep_lazy_trap_semantics() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("deep-constants");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"deep-constants\" {}\n",
    )
    .unwrap();
    let depth = 1200;
    let parentheses = format!("{}37{}", "(".repeat(depth), ")".repeat(depth));
    let arithmetic = format!("{}0{}", "1 + (".repeat(depth), ")".repeat(depth));
    let conditional = format!(
        "{}37{}",
        "if true { ".repeat(depth),
        " } else { 1 / 0 }".repeat(depth)
    );
    let alternative = format!("{}{{ 37 }}", "if false { 1 / 0 } else ".repeat(depth));
    let conversions = format!("{}-1{}", "Int64(".repeat(depth), ")".repeat(depth));
    let negations = format!("{}1{}", "-(".repeat(depth), ")".repeat(depth));
    let declarations = format!(
        "const SMALL: UInt8 = 2\n\
         const INFERRED: Bool = 1 < SMALL\n\
         const PARENS: UInt64 = {parentheses}\n\
         const SUM: UInt64 = {arithmetic}\n\
         const SELECTED: UInt64 = {conditional}\n\
         const ALTERNATIVE: UInt64 = {alternative}\n\
         const CONVERTED: Int64 = {conversions}\n\
         const NEGATED: Int64 = {negations}\n\
         const LAZY: Bool = false and (1 / 0 == 0) or true\n\
         const UNUSED_CAST: Int8 = if true {{ -5 }} else {{ Int8(200) }}\n\
         const UNUSED_NEGATION: Int8 = if false {{ -(Int8(-128)) }} else {{ -5 }}\n"
    );
    let main = "function marker() -> UInt8 ensures result == 0 { 0 }\n\
                function main() -> UInt8 {\n\
                if PARENS != 37 or SUM != 1200 or SELECTED != 37 or ALTERNATIVE != 37 { return 1 }\n\
                if CONVERTED != -1 or NEGATED != 1 { return 2 }\n\
                if LAZY == false or INFERRED == false { return 3 }\n\
                if UNUSED_CAST != -5 or UNUSED_NEGATION != -5 { return 4 }\nmarker()\n}\n";
    let source = format!("{declarations}{main}");
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        for args in [vec!["build"], vec!["check", "--replay-only"]] {
            succeed(bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            ));
        }
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/deep-constants"),
        )));
    }
    for invalid in [
        "const BAD: UInt8 = if false { 1 } else { 1 / 0 }\n",
        "const BAD: Bool = true and (1 / 0 == 0)\n",
        "const BAD: Bool = false or (1 / 0 == 0)\n",
        "const BAD: Int8 = -(Int8(-128))\n",
        "const BAD: UInt8 = if true { 1 } else { false }\n",
        "const BAD: UInt8 = if true { 1 } else { UNKNOWN }\n",
        "const BAD: UInt8 = if true { 1 } else { 300 }\n",
        "const CYCLE_A: UInt64 = if true { 1 } else { CYCLE_B }\nconst CYCLE_B: UInt64 = CYCLE_A\n",
    ] {
        fs::write(&entry, format!("{declarations}{invalid}{main}")).unwrap();
        for compiler in compilers {
            let rejected = bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .arg("check"),
            );
            assert_rejected(&rejected, &["constant"]);
        }
    }
}

#[test]
fn both_compilers_intern_thousands_of_distinct_container_shapes() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("container-shapes");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"container-shapes\" {}\n",
    )
    .unwrap();
    let mut source = String::new();
    for index in 0..1024 {
        source.push_str(&format!("record Item{index} {{ value: UInt64 }}\n"));
        for (name, ty) in [
            ("option", format!("Option<Item{index}>")),
            ("result", format!("Result<Item{index}, UInt8>")),
            ("storage", format!("Storage<Item{index}>")),
            ("channel", format!("Channel<Item{index}>")),
            ("send", format!("SendResult<Item{index}>")),
            ("receive", format!("ReceiveResult<Item{index}>")),
            ("close", format!("ReceiverCloseResult<Item{index}>")),
        ] {
            source.push_str(&format!(
                "function {name}{index}(value: {ty}) -> {ty} {{ value }}\n"
            ));
        }
    }
    source.push_str(
        r#"
function close_late(receiver: Receiver<Item1023>) -> () effects { host_io } {
    match close1023(try_close_receiver(receiver)) {
        ReceiverClosed => {},
        ReceiverBusy(remaining) => close_late(remaining),
    }
}

function main() -> UInt8 effects { host_io } {
    let late = Item1023 { value: 37 }
    let option: Option<Item1023> = option1023(Some(late))
    let first = match option { Some(item) => item.value, None => 0 }
    if first != 37 { return 1 }
    let result: Result<Item1023, UInt8> = result1023(Success(late))
    let second = match result { Success(item) => item.value, Error(_) => 0 }
    if second != 37 { return 2 }
    match allocate<Item1023>(1) {
        Success(storage) => {
            let mutable kept = storage1023(storage)
            initialize_next(kept, late)
            let observed = match pop_initialized(kept) {
                Some(item) => item.value,
                None => 0,
            }
            release_storage(kept)
            if observed != 37 { return 3 }
        },
        Error(_) => { return 4 },
    }
    match channel<Item1023>(1) {
        Success(pair) => {
            let kept = channel1023(pair)
            let sender = kept.sender
            let receiver = kept.receiver
            let sent = match send1023(try_send(sender, late)) {
                Sent => true,
                SendFull(_) => false,
                SendClosed(_) => false,
            }
            let received = match receive1023(try_receive(receiver)) {
                Received(item) => item.value,
                Empty => 0,
                Closed => 0,
            }
            close_sender(sender)
            close_late(receiver)
            if sent == false or received != 37 { return 5 }
        },
        Error(_) => { return 6 },
    }
    0
}
"#,
    );
    let entry = package.join("main.truss");
    fs::write(&entry, &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    for compiler in compilers {
        succeed(bounded_output(
            Command::new(compiler).current_dir(&package).arg("build"),
        ));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/container-shapes"),
        )));
    }
    for (valid, invalid) in [
        (
            "option1023(Some(late))",
            "option1023(Some(Item1022 { value: 37 }))",
        ),
        (
            "result1023(Success(late))",
            "result1023(Success(Item1022 { value: 37 }))",
        ),
        ("allocate<Item1023>(1)", "allocate<Item1022>(1)"),
        ("channel<Item1023>(1)", "channel<Item1022>(1)"),
    ] {
        fs::write(&entry, source.replace(valid, invalid)).unwrap();
        for compiler in compilers {
            let rejected =
                bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
            assert_rejected(&rejected, &["type", "expected", "channel"]);
        }
    }
}

#[test]
fn proof_depth_exhaustion_reports_a_budget_without_crashing() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("proof-depth-budget");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"proof-depth-budget\" {}\n",
    )
    .unwrap();
    let entry = package.join("main.truss");
    let predicate = format!("{}true{}", "true and (".repeat(1200), ")".repeat(1200));
    fs::write(
        &entry,
        format!(
            "function checked() -> UInt8 ensures {predicate} {{ 0 }}\n\
             function main() -> UInt8 {{ 0 }}\n"
        ),
    )
    .unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()] {
        let rejected = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
        let diagnostic = String::from_utf8_lossy(&rejected.stderr);
        assert_rejected(&rejected, &["proof"]);
        assert!(
            diagnostic.contains("proof") && diagnostic.contains("budget"),
            "missing proof budget diagnostic: {diagnostic}",
        );
    }

    // Each clause is shallow syntax, but their conjunction creates a deep
    // internal proof tree. The self-hosted recursive evaluator checks its
    // own budget before descending, independently of the source parser.
    fs::write(
        &entry,
        format!(
            "function checked() -> UInt8 {}ensures result == 0 {{ 0 }}\n\
             function main() -> UInt8 {{ 0 }}\n",
            "requires true ".repeat(1024),
        ),
    )
    .unwrap();
    let rejected = bounded_output(Command::new(stage_one).current_dir(&package).arg("check"));
    assert_rejected(&rejected, &["proof-search budget"]);
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("proof-search budget"),
        "{}",
        String::from_utf8_lossy(&rejected.stderr),
    );
}
