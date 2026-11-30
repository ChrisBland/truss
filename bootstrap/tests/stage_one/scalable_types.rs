use super::*;

fn bounded_generic_command(compiler: &Path, package: &Path, command: &str) -> Output {
    bounded_output(Command::new(compiler).current_dir(package).arg(command))
}

// Exercise identities through their actual consumers. More declarations alone
// would miss the old array/storage/channel encodings that aliased layout IDs.
#[test]
fn both_compilers_preserve_type_identity_past_bootstrap_table_sizes() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("scalable-types");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"scalable-types\" {}\n",
    )
    .unwrap();

    let mut source = String::new();
    for id in 0..160 {
        source.push_str(&format!("record Item{id} {{ value: UInt64 }}\n"));
    }
    for id in 0..80 {
        source.push_str(&format!(
            "function keep{id}<Element>(value: Element) -> Element {{ value }}\n"
        ));
    }
    source.push_str(
        r#"
function first(values: &Slice<Item159>) -> UInt64 effects { read(values) } {
    let selected = values[0]
    selected.value
}

function ordered(value: &Item159) -> Bool effects { read(value) } terminates {
    value.value <= 100
}
function worker(value: Item159) -> Item159 terminates { value }
function close(receiver: Receiver<Item159>) -> () effects { host_io } {
    match try_close_receiver(receiver) {
        ReceiverClosed => {},
        ReceiverBusy(remaining) => close(remaining),
    }
}
function main() -> UInt8 effects { host_io } {
    let a: [Item159; 2] = [Item159 { value: 17 }; 2]
    let b: [Item159; 3] = [Item159 { value: 29 }; 3]
    let copied: [Item159; 2] = [Item159 { value: 41 }; 2]
    if first(&a) != 17 or first(&b) != 29 or first(&copied) != 41 { return 1 }
    match allocate<Item159>(2) {
        Success(allocated) => {
            let mutable storage = allocated
            initialize_next(storage, Item159 { value: 53 })
            let kept = match pop_initialized(storage) {
                Some(item) => item.value == 53,
                None => false,
            }
            release_storage(storage)
            if kept == false { return 2 }
        },
        Error(_) => { return 3 },
    }
    match channel<Item159>(1) {
        Success(endpoints) => {
            let sender = endpoints.sender
            let receiver = endpoints.receiver
            let sent = match try_send(sender, Item159 { value: 61 }) {
                Sent => true,
                SendFull(_) => false,
                SendClosed(_) => false,
            }
            let received = match try_receive(receiver) {
                Received(item) => item.value == 61,
                Empty => false,
                Closed => false,
            }
            close_sender(sender)
            close(receiver)
            if sent == false or received == false { return 4 }
        },
        Error(_) => { return 5 },
    }
    match mutex(Item159 { value: 71 }, ordered) {
        Success(handle) => {
            let kept = match snapshot_mutex(handle) {
                Some(item) => item.value == 71,
                None => false,
            }
            release_mutex(handle)
            if kept == false { return 6 }
        },
        Error(_) => { return 7 },
    }
    let result = match spawn(worker, Item159 { value: 83 }) {
        Success(task) => join(task),
        Error(original) => original,
    }
    if result.value != 83 { return 8 }
"#,
    );
    for id in 0..80 {
        for ty in ["UInt8", "UInt16", "UInt32", "UInt64"] {
            source.push_str(&format!(
                "    let value{id}{ty} = keep{id}<{ty}>(97)\n    if value{id}{ty} != 97 {{ return 9 }}\n"
            ));
        }
    }
    source.push_str("    0\n}\n");
    fs::write(package.join("main.truss"), &source).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    for (index, compiler) in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one]
        .into_iter()
        .enumerate()
    {
        let image = fixture.0.join(format!("scalable-types-{index}"));
        succeed(bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image),
        ));
        succeed(bounded_output(&mut Command::new(image)));
    }

    // Distinct late layouts retain nominal identity after the tables grow.
    fs::write(
        package.join("main.truss"),
        source.replace(
            "let copied: [Item159; 2] = [Item159",
            "let copied: [Item159; 2] = [Item158",
        ),
    )
    .unwrap();
    for compiler in [Path::new(env!("CARGO_BIN_EXE_truss")), &stage_one] {
        let rejected = bounded_output(Command::new(compiler).current_dir(&package).arg("check"));
        assert_rejected(
            &rejected,
            &["type", "expected", "invalid expression or statement"],
        );
        let unpublished = fixture.0.join(format!(
            "rejected-{}",
            compiler.file_name().unwrap().to_string_lossy()
        ));
        let rejected_build = bounded_output(
            Command::new(compiler)
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&unpublished),
        );
        assert_rejected(
            &rejected_build,
            &["type", "expected", "invalid expression or statement"],
        );
        assert!(
            !unpublished.exists(),
            "rejected source published an executable"
        );
    }
}

#[test]
fn both_compilers_reject_expanding_generic_cycles_and_accept_finite_substitutions() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("generic-expansion");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"generic-expansion\" {}\n",
    )
    .unwrap();
    let prefix = "record Wrapped<Value> { tag: UInt8 }\n";
    let entry = package.join("main.truss");
    fs::write(&entry, "function main() -> UInt8 { 0 }\n").unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let compilers = [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()];
    let finite = [
        r#"
function rotate<First, Second>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { rotate<Second, First>(count - 1) }
}

function settle<First, Second>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { settle<Wrapped<UInt8>, First>(count - 1) }
}
function main() -> UInt8 { rotate<UInt8, Bool>(4) + settle<UInt8, Bool>(4) }
"#,
        r#"
function left<First, Second>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { right<Second, First>(count - 1) }
}
function right<First, Second>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { left<Second, First>(count - 1) }
}
function main() -> UInt8 { left<UInt8, Bool>(4) }
"#,
        // The array length names a constant, independently of a type
        // parameter with the same spelling; it creates no parameter edge.
        r#"
const Count: UnsignedWord = 2
function settle<First, Count>(count: UInt8) -> UInt8 {
    if count == 0 { 0 } else { settle<Wrapped<[UInt8; Count]>, First>(count - 1) }
}
function main() -> UInt8 { settle<UInt8, Bool>(4) }
"#,
    ];
    for source in finite {
        fs::write(&entry, format!("{prefix}{source}")).unwrap();
        for compiler in compilers {
            succeed(bounded_generic_command(compiler, &package, "run"));
        }
    }
    for source in [
        r#"
function grow<Value>(count: UInt8) -> UInt8 { grow<Wrapped<Value>>(count) }
function main() -> UInt8 { grow<UInt8>(0) }
"#,
        r#"
function left<Value>(count: UInt8) -> UInt8 { right<Wrapped<Value>>(count) }
function right<Value>(count: UInt8) -> UInt8 { left<Value>(count) }
function main() -> UInt8 { left<UInt8>(0) }
"#,
        r#"
function grow<First, Second>(count: UInt8) -> UInt8 { grow<Wrapped<Second>, First>(count) }
function main() -> UInt8 { grow<UInt8, Bool>(0) }
"#,
    ] {
        fs::write(&entry, format!("{prefix}{source}")).unwrap();
        for compiler in compilers {
            let rejected = bounded_generic_command(compiler, &package, "check");
            assert_rejected(&rejected, &[]);
            assert!(
                String::from_utf8_lossy(&rejected.stderr)
                    .contains("generic recursion expands type arguments"),
                "{}: {}",
                compiler.display(),
                String::from_utf8_lossy(&rejected.stderr)
            );
        }
    }
}

#[test]
fn every_parser_capacity_retry_grows_the_matching_runtime_table() {
    let fixture = Fixture::new();
    let package = fixture.0.join("parser-growth-driver");
    compiler_package::copy_to(&package);
    let main = package.join("main.truss");
    let mut source = fs::read_to_string(&main).unwrap().replacen(
        "function main()",
        "function saved_compiler_main()",
        1,
    );
    source.push_str(
        r#"
function growth_driver_field(kind: UnsignedWord) -> UnsignedWord {
    if kind == 1 { return PARSER_FUNCTION_CAPACITY }
    if kind == 2 { return PARSER_LOCAL_CAPACITY }
    if kind == 3 { return PARSER_LAYOUT_CAPACITY }
    if kind == 4 { return PARSER_CONSTANT_CAPACITY }
    if kind == 5 { return PARSER_GENERIC_CAPACITY }
    if kind == 6 { return PARSER_INSTANCE_CAPACITY }
    if kind == 7 { return PARSER_LOOP_CAPACITY }
    if kind == 8 { return PARSER_NODE_CAPACITY }
    if kind == 9 { return PARSER_ALIAS_CAPACITY }
    if kind == 10 { return PARSER_LAYOUT_POOL_CAPACITY }
    if kind == 11 { return PARSER_ARRAY_CAPACITY }
    if kind == 12 { return PARSER_BINDER_CAPACITY }
    PARSER_GENERIC_GRAPH_CAPACITY
}
function main() -> UInt8 {
    let mutable plan: [UnsignedWord; PARSER_PLAN_WORDS] = [16; PARSER_PLAN_WORDS]
    let mutable before: [UnsignedWord; PARSER_FUNCTION_BASE] = [0; PARSER_FUNCTION_BASE]
    let mutable after: [UnsignedWord; PARSER_FUNCTION_BASE] = [0; PARSER_FUNCTION_BASE]
    let mutable kind: UnsignedWord = 1
    while kind <= PARSER_PLAN_WORDS {
        if parser_layout_workspace(&plan, 0, 0, &mutable before) == 0 { return 1 }
        if parser_grow_plan(&mutable plan, kind) == false { return 2 }
        if parser_layout_workspace(&plan, 0, 0, &mutable after) == 0 { return 3 }
        let field = growth_driver_field(kind)
        if after[field] <= before[field] { return UInt8(kind + 10) }
        kind = kind + 1
    }
    0
}
"#,
    );
    fs::write(main, source).unwrap();
    let image = fixture.0.join("parser-growth-driver-image");
    fixture.bootstrap(&package, &image);
    succeed(bounded_output(&mut Command::new(image)));
}
