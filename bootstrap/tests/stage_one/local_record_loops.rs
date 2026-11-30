use super::*;

const SOURCE: &str = r#"
record Cell { value: UInt8 }
record Counter { step: Cell, total: Cell }

function advance(total: &mutable Cell, step: &Cell) -> ()
    effects { read(total), write(total), read(step) }
    requires total.value < 8 and step.value == 1
    ensures total.value == old(total.value) + 1
    terminates
{
    total.value = total.value + step.value
}

function count(limit: UInt8) -> UInt8
    requires limit <= 8
    ensures result == limit
    terminates
{
    let mutable counter = Counter { step: Cell { value: 1 }, total: Cell { value: 0 } }
    let mutable index: UInt8 = 0
    while index < limit
        invariant index <= limit and counter.total.value == index and counter.step.value == 1
        decreases to_natural(limit) - to_natural(index)
    {
        advance(&mutable counter.total, &counter.step)
        index = index + 1
    }
    counter.total.value
}

function main() -> UInt8 {
    if count(0) == 0 and count(8) == 8 { 0 } else { 1 }
}
"#;

const STALE: &str = r#"
record Cell { value: UInt8 }

function set(target: &mutable Cell, source: &Cell) -> ()
    effects { write(target), read(source) }
    ensures target.value == source.value
    terminates
{
    target.value = source.value
}

function stale(limit: UInt8) -> () terminates {
    let mutable target = Cell { value: 0 }
    let replacement = Cell { value: 1 }
    let mutable index: UInt8 = 0
    while index < limit
        invariant index <= limit
        decreases to_natural(limit) - to_natural(index)
    {
        proof { assert target.value == 0 }
        set(&mutable target, &replacement)
        index = index + 1
    }
}

function main() -> UInt8 { stale(2); 0 }
"#;

#[test]
fn both_compilers_check_local_record_borrows_across_loop_iterations() {
    let fixture = Fixture::new();
    let c1 = fixture.stage_one();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let package = fixture.0.join("local-record-loops");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"local-record-loops\" {}",
    )
    .unwrap();
    let source = package.join("main.truss");
    fs::write(&source, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));

    let run = |tool: &Path, action: &str| {
        Command::new(tool)
            .env("PATH", "/nonexistent")
            .current_dir(&package)
            .arg(action)
            .output()
            .unwrap()
    };
    for tool in [c0, c1.as_path()] {
        succeed(run(tool, "run"));
    }

    fs::write(source, STALE).unwrap();
    for tool in [c0, c1.as_path()] {
        let rejected = run(tool, "check");
        let diagnostic = String::from_utf8_lossy(&rejected.stderr);
        assert!(
            !rejected.status.success()
                && (diagnostic.contains("proof assertion")
                    || diagnostic.contains("prove this assertion")),
            "{tool:?}: {diagnostic}"
        );
    }
}
