use super::*;

const SOURCE: &str = r#"
function keep(value: Storage<UInt16>) -> Storage<UInt16>
    ensures same_allocation(result, old(value))
{ value }

function twice(value: Storage<UInt16>) -> Storage<UInt16>
    ensures same_allocation(result, old(value))
{ keep(keep(value)) }

function select(first: Storage<UInt16>, second: Storage<UInt16>, select_first: Bool)
    -> Result<Storage<UInt16>, Storage<UInt16>> effects { host_io }
    ensures match result {
        Success(x) => same_allocation(x, old(first)),
        Error(y) => same_allocation(y, old(second)),
    }
{
    if select_first { release_storage(second); return Success(first) }
    release_storage(first)
    Error(second)
}

function check_choice(first: Storage<UInt16>, second: Storage<UInt16>, select_first: Bool) -> ()
    effects { host_io }
{
    match select(first, second, select_first) {
        Success(x) => {
            proof { assert same_allocation(x, old(first)) }
            release_storage(x)
        },
        Error(y) => {
            proof { assert same_allocation(y, old(second)) }
            release_storage(y)
        },
    }
}

function replace_empty(value: Storage<UInt16>) -> Storage<UInt16> effects { host_io }
    requires value.len == 0 and value.capacity == 4
    ensures result.capacity == old(value.capacity) and same_elements(result, old(value))
{
    let replacement = match allocate<UInt16>(4) {
        Success(x) => x,
        Error(_) => { return value },
    }
    release_storage(value)
    replacement
}

function modify(value: Storage<UInt16>) -> Storage<UInt16>
    requires value.len > 0
    ensures same_allocation(result, old(value))
{
    let mutable owner = value
    owner[0] = 377
    owner
}

function touch_loop(input: Storage<UInt16>, count: UInt16) -> Storage<UInt16>
    requires input.len > 0
    ensures same_allocation(result, old(input)) and result.len > 0
{
    let mutable value = input
    let mutable i: UInt16 = 0
    while i < count
        invariant value.len > 0
        invariant same_allocation(value, old(input))
        decreases count - i
    {
        value[0] = i
        i = i + 1
    }
    value
}


function no_mapping(first: Storage<UInt16>, second: Storage<UInt16>) -> () effects { host_io }
    requires first.capacity == 0 and second.capacity == 0
{
    proof { assert same_allocation(first, second) }
    release_storage(first)
    release_storage(second)
}

function exercise() -> Result<UInt8, AllocationError> effects { host_io } {
    let left = try allocate<UInt16>(0)
    let right = match allocate<UInt16>(0) {
        Success(x) => x,
        Error(reason) => { release_storage(left); return Error(reason) },
    }
    no_mapping(left, right)
    let empty = try allocate<UInt16>(4)
    let mutable changed = replace_empty(empty)
    let ready = initialize_next(changed, 12)
    proof { assert ready }
    let mutable kept = twice(modify(touch_loop(changed, 2)))
    let observed = match pop_initialized(kept) { Some(x) => x, None => 0 }
    release_storage(kept)
    Success(if observed == 377 { 0 } else { 1 })
}

function main() -> UInt8 effects { host_io } {
    match exercise() { Success(x) => x, Error(_) => 2 }
}
"#;

#[test]
fn both_compilers_track_allocations_independently_of_contents() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("allocation-identity");
    fs::create_dir(&package).unwrap();
    fs::write(
        package.join("package.truss"),
        "package \"allocation-identity\" {}",
    )
    .unwrap();
    let entry = package.join("main.truss");
    fs::write(&entry, SOURCE).unwrap();
    succeed(provider_cli(&package, "lock", &[]));
    let run = |compiler: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(args),
        )
    };
    let mutations = [
        (
            "and same_elements(result, old(value))",
            "and same_elements(result, old(value)) and same_allocation(result, old(value))",
            "proof.postcondition",
        ),
        (
            "ensures same_allocation(result, old(value))\n{\n    let mutable owner",
            "ensures same_elements(result, old(value))\n{\n    let mutable owner",
            "proof.postcondition",
        ),
        (
            "assert same_allocation(y, old(second))",
            "assert same_allocation(y, old(first))",
            "proof.assertion",
        ),
        (
            "requires first.capacity == 0 and second.capacity == 0",
            "requires first.len == 0 and second.len == 0",
            "proof.assertion",
        ),
    ];
    for compiler in [c0, c1.as_path()] {
        fs::write(&entry, SOURCE).unwrap();
        succeed(run(compiler, &["build"]));
        succeed(run(compiler, &["check", "--replay-only"]));
        succeed(bounded_output(&mut Command::new(
            package.join("build/aarch64-apple-darwin/allocation-identity"),
        )));
        for (from, to, failed_obligation) in mutations {
            assert_eq!(SOURCE.matches(from).count(), 1);
            fs::write(&entry, SOURCE.replace(from, to)).unwrap();
            assert_rejected(
                &run(compiler, &["check", "--diagnostic-format=json"]),
                &[failed_obligation],
            );
            assert_rejected(
                &run(
                    compiler,
                    &["check", "--replay-only", "--diagnostic-format=json"],
                ),
                &[failed_obligation, "proof.stale-evidence"],
            );
        }
    }
}
