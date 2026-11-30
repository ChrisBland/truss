use std::{
    io::Read,
    net::{Ipv4Addr, TcpListener, TcpStream},
    process::{Child, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

use super::*;

const MANIFEST: &str = r#"package "transport-workers" {
    requires Tcp from "truss/network/tcp" version "1.0.0"
    bind Tcp to provider "truss/network/tcp/system" version "1.0.0"
    requires ProcessWorkers from "truss/system/process-workers" version "1.0.0"
    bind ProcessWorkers to provider "truss/system/process-workers/system" version "1.0.0"
    requires Clock from "truss/system/clock" version "1.0.0"
    bind Clock to provider "truss/system/clock/system" version "1.0.0"
    requires Files from "truss/io/files" version "1.0.0"
    bind Files to provider "truss/io/files/local" version "1.0.0"
}"#;

const APPLICATION: &str = r#"
function deadline(nanoseconds: UnsignedWord) -> UnsignedWord
    imports Time = Clock effects { host_io }
{
    match Time.monotonic_nanoseconds() {
        Reading(now) => now + nanoseconds,
        ClockUnavailable => 0,
    }
}

function accept_times_out(listener: &mutable Net.Listener) -> Bool
    imports Net = Tcp effects { host_io, read(listener), write(listener) }
{
    let empty = Net.accept_until(listener, deadline(20000000))
    let timed_out = match Net.accept_status(&empty) {
        Connected => false,
        AcceptTimedOut => true,
        AcceptRetryable(_) => false,
        AcceptFailed(_) => false,
    }
    let closed = Net.close_stream(empty)
    timed_out and closed
}

function service(stream: &mutable Net.Stream) -> Bool
    imports Net = Tcp, Workers = ProcessWorkers effects { host_io, read(stream), write(stream) }
{
    let mutable byte: [UInt8; 1] = [0]
    let timed_out = match Net.receive_until(stream, &mutable byte, deadline(80000000)) {
        Transferred(_) => false,
        PeerClosed => false,
        TransferTimedOut => true,
        TransferFailed(_) => false,
    }
    if timed_out == false { return false }
    let notified = match Net.send_until(stream, &"t", deadline(5000000000)) {
        Transferred(count) => count == 1,
        PeerClosed => false,
        TransferTimedOut => false,
        TransferFailed(_) => false,
    }
    if notified == false { return false }
    match Net.receive_until(stream, &mutable byte, deadline(5000000000)) {
        Transferred(_) => false,
        PeerClosed => false,
        TransferTimedOut => false,
        TransferFailed(_) => Workers.termination_requested(),
    }
}

function worker(listener: &mutable Net.Listener, pool: &Workers.Pool) -> Bool
    imports Net = Tcp, Workers = ProcessWorkers effects { host_io, read(listener), write(listener), read(pool) }
{
    let supervised = Workers.supervisor_alive(pool)
    let mutable stream = Net.accept_until(listener, deadline(5000000000))
    let open = Net.stream_open(&stream)
    let served = supervised and open and service(&mutable stream)
    let stream_closed = Net.close_stream(stream)
    served and stream_closed
}

function supervisor(listener: &Net.Listener) -> Bool
    imports Net = Tcp, Workers = ProcessWorkers, F = Files effects { host_io, read(listener) }
{
    let port = Net.local_port(listener)
    let bytes: [UInt8; 2] = [UInt8(port / 256), UInt8(port modulo 256)]
    let mutable ready = F.write_all_output(&bytes)
    while Workers.termination_requested() == false and ready {
        ready = Workers.pause(10)
    }
    ready
}

function main() -> UInt8 imports Net = Tcp, Workers = ProcessWorkers, F = Files effects { host_io } {
    let mutable listener = Net.listen_ipv4(Net.ipv4(127, 0, 0, 1), 0)
    if Net.listener_open(&listener) == false or accept_times_out(&mutable listener) == false {
        Net.close_listener(listener);
        return 4
    }
    let mutable pool = Workers.begin()
    if Workers.capacity() == 0 {
        Net.close_listener(listener);
        Workers.close(pool);
        return 5
    }
    match Workers.start_worker(&mutable pool) {
        Child => {
            let served = worker(&mutable listener, &pool)
            let listener_closed = Net.close_listener(listener)
            let retired = Workers.close(pool)
            if served and listener_closed and retired and F.write_all_output(&"c") { 0 } else { 2 }
        },
        Started => {
            let ready = supervisor(&listener)
            let listener_closed = Net.close_listener(listener)
            let retired = Workers.close(pool)
            if ready and listener_closed and retired { 0 } else { 3 }
        },
        WorkerLimit => {
            Net.close_listener(listener);
            Workers.close(pool);
            6
        },
        SpawnFailed(_) => {
            Net.close_listener(listener);
            Workers.close(pool);
            7
        },
    }
}
"#;

struct RunningChild(Child);

impl Drop for RunningChild {
    fn drop(&mut self) {
        if self.0.try_wait().ok().flatten().is_none() {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

fn exercise(image: &Path) {
    let mut process = RunningChild(Command::new(image).stdout(Stdio::piped()).spawn().unwrap());
    let mut stdout = process.0.stdout.take().unwrap();
    let (output, events) = mpsc::channel();
    let reader = thread::spawn(move || {
        let mut port = [0; 2];
        stdout.read_exact(&mut port).unwrap();
        output.send(port).unwrap();
        let mut marker = [0; 2];
        let count = stdout.read(&mut marker).unwrap();
        if count == 1 {
            output.send(marker).unwrap();
        }
    });
    let timeout = Duration::from_secs(5);
    let port = u16::from_be_bytes(events.recv_timeout(timeout).unwrap());
    let mut connection =
        TcpStream::connect_timeout(&(Ipv4Addr::LOCALHOST, port).into(), timeout).unwrap();
    connection.set_read_timeout(Some(timeout)).unwrap();
    let mut notified = [0];
    connection.read_exact(&mut notified).unwrap();
    assert_eq!(notified, *b"t");
    succeed(
        Command::new("/bin/kill")
            .args(["-TERM", &process.0.id().to_string()])
            .output()
            .unwrap(),
    );
    assert_eq!(events.recv_timeout(timeout).unwrap(), [b'c', 0]);
    assert_eq!(connection.read(&mut notified).unwrap(), 0);
    let cutoff = Instant::now() + timeout;
    let exit = loop {
        if let Some(exit) = process.0.try_wait().unwrap() {
            break exit;
        }
        assert!(
            Instant::now() < cutoff,
            "supervisor did not reap its worker"
        );
        thread::sleep(Duration::from_millis(10));
    };
    assert!(exit.success(), "{exit}");
    reader.join().unwrap();
}

#[test]
fn both_compilers_run_tcp_deadlines_and_gracefully_stop_an_active_worker() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("transport");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    fs::write(package.join("main.truss"), APPLICATION).unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(provider_cli(&package, "lock", &[]));
    let loopback = match TcpListener::bind((Ipv4Addr::LOCALHOST, 0)) {
        Ok(_) => true,
        Err(error) if error.kind() == io::ErrorKind::PermissionDenied => {
            eprintln!("Loopback permission unavailable. Checking both compiler builds.");
            false
        }
        Err(error) => panic!("Could not bind a loopback test socket: {error}"),
    };
    for (index, compiler) in [Path::new(env!("CARGO_BIN_EXE_truss")), stage_one.as_path()]
        .into_iter()
        .enumerate()
    {
        let image = fixture.0.join(format!("transport-{index}"));
        succeed(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image)
                .output()
                .unwrap(),
        );
        if loopback {
            exercise(&image);
        }
    }
}

#[test]
fn both_compilers_replay_published_darwin_process_workers() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../library/system/process-workers");
    let client = fixture.0.join("process-workers-replay");
    let provider = client.join("packages/truss/system/process-workers/system/1.0.0");
    fs::create_dir(&client).unwrap();
    fs::write(
        client.join("package.truss"),
        r#"package "example/process-workers-smoke" {
    requires ProcessWorkers from "truss/system/process-workers" version "1.0.0"
    bind ProcessWorkers to provider "truss/system/process-workers/system" version "1.0.0"
}
"#,
    )
    .unwrap();
    compiler_package::copy_dependencies(&client);
    fs::write(
        client.join("main.truss"),
        r#"function main() -> UInt8 imports Workers = ProcessWorkers effects { host_io } {
    let mutable pool = Workers.begin()
    match Workers.start_worker(&mutable pool) {
        Child => {
            let allowed = Workers.supervisor_alive(&pool)
            let closed = Workers.close(pool)
            if allowed and closed { 7 } else { 8 }
        },
        Started => {
            let mutable tick: UnsignedWord = 0
            while tick < 100 {
                match Workers.poll(&mutable pool) {
                    Exited(status) => {
                        let closed = Workers.close(pool)
                        return if closed and status == 7 { 0 } else { 10 }
                    },
                    WaitFailed(_) => {
                        Workers.close(pool);
                        return 11
                    },
                    Running => {},
                };
                Workers.pause(10);
                tick = tick + 1
            }
            Workers.close(pool);
            12
        },
        WorkerLimit => {
            Workers.close(pool);
            13
        },
        SpawnFailed(_) => {
            Workers.close(pool);
            14
        },
    }
}
"#,
    )
    .unwrap();

    let bootstrap = Path::new(env!("CARGO_BIN_EXE_truss"));
    let compilers = [bootstrap, stage_one.as_path()];
    let run = |compiler: &Path, package: &Path, args: &[&str]| {
        bounded_output(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(package)
                .args(args),
        )
    };
    let lock = client.join("package.lock");
    succeed(run(bootstrap, &client, &["lock"]));
    let pinned = fs::read(&lock).unwrap();
    succeed(run(&stage_one, &client, &["lock"]));
    assert_eq!(fs::read(&lock).unwrap(), pinned);
    let cold = run(bootstrap, &client, &["check", "--proof-work-stats"]);
    assert!(String::from_utf8_lossy(&cold.stderr).contains(
        "provider truss/system/process-workers/system@1.0.0:ProcessWorkers replayed=0 searched=0"
    ));
    succeed(cold);
    let proof = provider.join("macos/package.proof");
    let checked = fs::read(&proof).unwrap();
    let mut corrupted = checked.clone();
    *corrupted.last_mut().unwrap() ^= 1;
    for compiler in compilers {
        succeed(run(compiler, &client, &["check", "--replay-only"]));
        succeed(run(compiler, &client, &["build", "-o", "workers-smoke"]));
        succeed(bounded_output(&mut Command::new(
            client.join("workers-smoke"),
        )));

        fs::write(&proof, &corrupted).unwrap();
        succeed(run(compiler, &client, &["lock"]));
        assert_rejected(&run(compiler, &client, &["check"]), &["package.proof"]);
        fs::remove_file(&proof).unwrap();
        assert_rejected(&run(compiler, &client, &["check"]), &["proof"]);
        fs::write(&proof, &checked).unwrap();
        fs::write(&lock, &pinned).unwrap();
    }

    let author = fixture.0.join("process-workers-author");
    compiler_package::copy_published_package(&root.join("system"), &author, Some("macos"));
    compiler_package::copy_dependencies(&author);
    let source = author.join("macos/darwin_process_workers.truss");
    let body = fs::read_to_string(&source).unwrap();
    for compiler in compilers {
        succeed(run(compiler, &author, &["proof", "check"]));
    }
    let invalid = body.replace(
        "pool.children[slot] = child",
        "pool.children[slot + 1] = child",
    );
    assert_ne!(invalid, body);
    fs::write(source, invalid).unwrap();
    for compiler in compilers {
        assert_rejected(
            &run(compiler, &author, &["proof", "update"]),
            &["package.proof"],
        );
        assert_eq!(
            fs::read(author.join("macos/package.proof")).unwrap(),
            checked
        );
    }
}
