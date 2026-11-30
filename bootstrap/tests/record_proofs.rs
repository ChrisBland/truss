use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

struct Fixture(PathBuf);

impl Fixture {
    fn new(manifest: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let serial = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "truss-record-proof-{}-{serial}",
                std::process::id()
            ));
            match fs::create_dir(&path) {
                Ok(()) => {
                    let fixture = Self(path);
                    fixture.write("package.truss", manifest);
                    return fixture;
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => panic!("creating record-proof fixture: {error}"),
            }
        }
    }

    fn write(&self, relative: &str, contents: &str) {
        let path = self.0.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    fn dependency(&self, id: &str, source: &str) {
        let directory = format!("packages/{id}/1");
        self.write(
            &format!("{directory}/package.truss"),
            &format!("package \"{id}\" {{}}"),
        );
        self.write(&format!("{directory}/module.truss"), source);
    }

    fn truss(&self, action: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .arg(action)
            .arg(&self.0)
            .output()
            .unwrap()
    }

    fn succeeds(&self, action: &str) {
        let output = self.truss(action);
        assert!(
            output.status.success(),
            "{action}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    fn rejects(&self, expected: &str) {
        let output = self.truss("check");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && stderr.contains(expected),
            "{stderr}"
        );
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const COUNTER: &str = r#"
record Counter { count: UInt8, active: Bool }

function make(count: UInt8) -> Counter
    ensures result.count == count and result.active
    terminates
{
    Counter { count: count, active: true }
}

function bump(counter: &mutable Counter) -> ()
    effects { read(counter), write(counter) }
    requires counter.count < 255
    ensures counter.count == old(counter.count) + 1
        and counter.active == old(counter.active)
    terminates
{
    counter.count = counter.count + 1
}

function observe(counter: &mutable Counter) -> UInt8
    effects { read(counter) }
    ensures result == old(counter.count)
    terminates
{
    counter.count
}

function main() -> UInt8 {
    let mutable counter = make(41)
    let snapshot = counter
    bump(&mutable counter)
    let observed = observe(&mutable counter)
    proof {
        assert counter.count == 42 and observed == 42
        assert snapshot.count == 41 and counter.active
    }
    if counter.count == 42 and observed == 42 { 0 } else { 1 }
}
"#;

#[test]
fn proves_mutable_fields_old_snapshots_and_by_value_results() {
    let fixture = Fixture::new("package \"counter\" {}");
    fixture.write("main.truss", COUNTER);
    fixture.succeeds("lock");
    fixture.succeeds("check");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fixture.succeeds("run");

    for (from, to, expected) in [
        (
            "make(41)",
            "make(255)",
            "precondition of bump is not established",
        ),
        (
            "counter.count = counter.count + 1",
            "counter.count = counter.count",
            "postcondition is not established",
        ),
        (
            "requires counter.count < 255",
            "requires counter.count <= 255",
            "cannot prove arithmetic fits",
        ),
    ] {
        fixture.write("main.truss", &COUNTER.replace(from, to));
        fixture.rejects(expected);
    }
}

#[test]
fn forgets_fields_after_an_unspecified_write() {
    let fixture = Fixture::new("package \"havoc\" {}");
    fixture.write(
        "main.truss",
        r#"
record Cell { count: UInt8 }
function reset(cell: &mutable Cell) -> () effects { write(cell) } { cell.count = 0 }
function main() -> UInt8 {
    let mutable cell = Cell { count: 8 }
    reset(&mutable cell)
    proof { assert cell.count == 8 }
    0
}
"#,
    );
    fixture.succeeds("lock");
    fixture.rejects("proof assertion is not established");
}

#[test]
fn proves_a_loop_that_updates_a_borrowed_record() {
    let fixture = Fixture::new("package \"loop\" {}");
    fixture.write(
        "main.truss",
        r#"
record Cell { count: UInt8 }
function raise(cell: &mutable Cell) -> ()
    effects { read(cell), write(cell) }
    requires cell.count <= 3
    ensures cell.count == 3
    terminates
{
    while cell.count < 3
        invariant cell.count <= 3
        decreases 3 - to_natural(cell.count)
    {
        cell.count = cell.count + 1
    }
}
function main() -> UInt8 {
    let mutable cell = Cell { count: 1 }
    raise(&mutable cell)
    proof { assert cell.count == 3 }
    if cell.count == 3 { 0 } else { 1 }
}
"#,
    );
    fixture.succeeds("lock");
    fixture.succeeds("check");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fixture.succeeds("run");
}

#[test]
fn verifies_record_updates_through_a_bound_provider_and_preserves_disjoint_fields() {
    let fixture = Fixture::new(
        r#"package "provider-proof" {
            requires Counter from "contracts/counter" version "1"
            bind Counter to provider "providers/counter" version "1"
        }"#,
    );
    fixture.dependency(
        "contracts/counter",
        r#"
record Cell { count: UInt8 }
record Pair { left: Cell, right: Cell }

contract Counter {
    function make_pair(left: UInt8, right: UInt8) -> Pair
        ensures result.left.count == left and result.right.count == right
        terminates

    function bump(cell: &mutable Cell) -> ()
        effects { read(cell), write(cell) }
        requires cell.count < 255
        ensures cell.count == old(cell.count) + 1
        terminates
}
"#,
    );
    fixture.dependency(
        "providers/counter",
        r#"
implementation Native of Counter {
    function make_pair(x: UInt8, y: UInt8) -> Pair {
        Pair { left: Cell { count: x }, right: Cell { count: y } }
    }
    function bump(target: &mutable Cell) -> () { target.count = target.count + 1 }
}
"#,
    );
    fixture.write(
        "main.truss",
        r#"
function main() -> UInt8 imports C = Counter {
    let mutable pair = C.make_pair(9, 22)
    C.bump(&mutable pair.left)
    proof { assert pair.left.count == 10 and pair.right.count == 22 }
    if pair.left.count == 10 and pair.right.count == 22 { 0 } else { 1 }
}
"#,
    );
    fixture.succeeds("lock");
    fixture.succeeds("check");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fixture.succeeds("run");
}
