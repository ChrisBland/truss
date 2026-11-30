use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT_FIXTURE: AtomicUsize = AtomicUsize::new(0);

const CLIENT: &str = r#"
function make() -> A.Queue imports A = Inbox { A.create() }

function take(queue: &mutable Public.Queue) -> Result<UInt8, A.QueueError>
    imports A = Inbox, Public = Inbox
    effects { read(queue) }
{
    A.take(queue)
}

function main() -> UInt8 imports A = Inbox, B = Outbox {
    let mutable incoming: A.Queue = make()
    let mutable outgoing: B.Queue = B.create()
    let left: Result<UInt8, A.QueueError> = take(&mutable incoming)
    let right: Result<UInt8, B.QueueError> = B.take(&mutable outgoing)
    let first = match left { Success(byte) => byte, Error(_) => 0 }
    let second = match right { Success(byte) => byte, Error(_) => 0 }
    if first == 21 and second == 43 { 0 } else { 1 }
}
"#;

struct Package(PathBuf);

impl Package {
    fn new() -> Self {
        let root = loop {
            let id = NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed);
            let candidate =
                std::env::temp_dir().join(format!("truss-associated-{}-{id}", std::process::id()));
            match fs::create_dir(&candidate) {
                Ok(()) => break candidate,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("creating associated-type fixture: {error}"),
            }
        };
        let package = Self(root);
        package.write(
            "package.truss",
            r#"
package "associated" {
    requires Inbox from "net/inbox" version "1"
    bind Inbox to provider "tests/inbox" version "1"
    requires Outbox from "net/outbox" version "1"
    bind Outbox to provider "tests/outbox" version "1"
}
"#,
        );
        for (contract, name, fields, value) in [
            ("Inbox", "inbox", "padding: [UInt8; 8], byte: UInt8", 21),
            ("Outbox", "outbox", "byte: UInt8, padding: [UInt8; 8]", 43),
        ] {
            let requirement = format!("net/{name}");
            let provider = format!("tests/{name}");
            package.dependency(
                &requirement,
                &format!(
                    r#"
contract {contract} {{
    opaque owned type Queue
    enum QueueError {{ Empty }}
    function create() -> Queue terminates
    function take(queue: &mutable Queue) -> Result<UInt8, QueueError>
        effects {{ read(queue) }}
        terminates
}}
"#
                ),
            );
            package.dependency(
                &provider,
                &format!(
                    r#"
implementation Native of {contract} {{
    representation Queue {{ {fields} }}
    function create() -> Queue {{ Queue {{ byte: {value}, padding: [0; 8] }} }}
    function take(queue: &mutable Queue) -> Result<UInt8, QueueError> {{ Success(queue.byte) }}
}}
"#
                ),
            );
        }
        package.write("main.truss", CLIENT);
        package.success("lock");
        package
    }

    fn dependency(&self, id: &str, source: &str) {
        let root = self.0.join("packages").join(id).join("1");
        fs::create_dir_all(&root).unwrap();
        fs::write(
            root.join("package.truss"),
            format!("package \"{id}\" {{}}\n"),
        )
        .unwrap();
        fs::write(root.join("module.truss"), source).unwrap();
    }

    fn write(&self, path: &str, source: &str) {
        fs::write(self.0.join(path), source).unwrap();
    }

    fn command(&self, verb: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_truss"))
            .current_dir(&self.0)
            .arg(verb)
            .output()
            .unwrap()
    }

    fn success(&self, verb: &str) {
        let output = self.command(verb);
        assert!(
            output.status.success(),
            "{verb}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    fn rejects(&self, expected: &str) {
        let output = self.command("check");
        assert!(!output.status.success(), "{output:?}");
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(error.contains(expected), "{error}");
    }
}

impl Drop for Package {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn associated_types_resolve_to_imported_binding_instances() {
    let package = Package::new();
    package.success("check");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    package.success("run");

    for (old, changed, expected) in [
        (
            "incoming: A.Queue",
            "incoming: B.Queue",
            "expected Aggregate",
        ),
        (
            "left: Result<UInt8, A.QueueError>",
            "left: Result<UInt8, B.QueueError>",
            "expected Aggregate",
        ),
        (
            "queue: &mutable Public.Queue",
            "queue: &mutable Missing.Queue",
            "unknown import alias Missing",
        ),
        (
            "queue: &mutable Public.Queue",
            "queue: &mutable Public.Unknown",
            "unknown associated type Public.Unknown",
        ),
    ] {
        package.write("main.truss", &CLIENT.replace(old, changed));
        package.rejects(expected);
    }
}

#[test]
fn naming_an_associated_type_preserves_representation_privacy() {
    let package = Package::new();
    let source = format!(
        "{CLIENT}\n{}",
        r#"
function expose(queue: &A.Queue) -> UInt8 imports A = Inbox effects { read(queue) } {
    queue.byte
}
"#
    );
    package.write("main.truss", &source);
    package.rejects("opaque representation fields are private");
}

#[test]
fn provider_associated_types_follow_its_own_dependency_scope() {
    let package = Package::new();
    for (contract, name, value) in [("Inbox", "inbox", 21), ("Outbox", "outbox", 43)] {
        package.write(
            &format!("packages/tests/{name}/1/package.truss"),
            &format!(
                r#"
package "tests/{name}" {{
    requires Buffer from "net/{name}-buffer" version "1"
    bind Buffer to provider "tests/{name}-buffer" version "1"
}}
"#
            ),
        );
        package.dependency(
            &format!("net/{name}-buffer"),
            r#"
contract Buffer {
    opaque owned type Token
    function make() -> Token terminates
    function byte(token: &Token) -> UInt8 effects { read(token) } terminates
}
"#,
        );
        package.dependency(
            &format!("tests/{name}-buffer"),
            &format!(
                r#"
implementation Native of Buffer {{
    representation Token {{ stored: UInt8 }}
    function make() -> Token {{ Token {{ stored: {value} }} }}
    function byte(token: &Token) -> UInt8 {{ token.stored }}
}}
"#
            ),
        );
        package.write(
            &format!("packages/tests/{name}/1/module.truss"),
            &format!(
                r#"
implementation Native of {contract} {{
    representation Queue {{ byte: UInt8 }}
    function create() -> Queue imports Inner = Buffer {{
        let token: Inner.Token = Inner.make()
        Queue {{ byte: Inner.byte(&token) }}
    }}
    function take(queue: &mutable Queue) -> Result<UInt8, QueueError> {{ Success(queue.byte) }}
}}
"#
            ),
        );
    }
    package.success("lock");
    package.success("check");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    package.success("run");
}
