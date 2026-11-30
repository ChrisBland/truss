use super::*;
use std::net::{Ipv6Addr, TcpListener};

const MANIFEST: &str = r#"package "tcp-ipv6" {
    requires Tcp from "truss/network/tcp" version "1.0.0"
    requires Clock from "truss/system/clock" version "1.0.0"
    bind Tcp to provider "truss/network/tcp/system" version "1.0.0"
    bind Clock to provider "truss/system/clock/system" version "1.0.0"
}"#;

const SOURCE: &str = r#"
function connect(ipv6: Bool, port: UInt16, deadline: UInt64) -> Net.Stream
    imports Net = Tcp effects { host_io }
{
    if ipv6 {
        Net.connect_ipv6(Net.ipv6(0, 1, 0), port, deadline)
    } else {
        Net.connect_ipv4(Net.ipv4(127, 0, 0, 1), port, deadline)
    }
}

function send_one(stream: &mutable Net.Stream, input: &Slice<UInt8>, deadline: UInt64) -> Bool
    imports Net = Tcp effects { host_io, read(stream), write(stream), read(input) }
{
    match Net.send_until(stream, input, deadline) {
        Transferred(count) => count == 1,
        PeerClosed => false, TransferTimedOut => false, TransferFailed(_) => false,
    }
}

function receive_one(stream: &mutable Net.Stream, expected: UInt8, deadline: UInt64) -> Bool
    imports Net = Tcp effects { host_io, read(stream), write(stream) }
{
    let mutable output: [UInt8; 1] = [0; 1]
    match Net.receive_until(stream, &mutable output, deadline) {
        Transferred(count) => count == 1 and output[0] == expected,
        PeerClosed => false, TransferTimedOut => false, TransferFailed(_) => false,
    }
}

function exchange(listener: &mutable Net.Listener, ipv6: Bool, port: UInt16, deadline: UInt64) -> Bool
    imports Net = Tcp effects { host_io, read(listener), write(listener) }
{
    let expired = connect(ipv6, port, 0)
    let timed_out = match Net.connect_status(&expired) {
        ConnectTimedOut => true, ConnectionOpened => false, ConnectFailed(_) => false,
    }
    let expired_open = Net.stream_open(&expired)
    let expired_closed = Net.close_stream(expired)
    if timed_out == false or expired_open or expired_closed == false { return false }

    let mutable client = connect(ipv6, port, deadline)
    let connected = match Net.connect_status(&client) {
        ConnectionOpened => true, ConnectTimedOut => false, ConnectFailed(_) => false,
    }
    if connected == false {
        Net.close_stream(client);
        return false
    }
    let mutable server = Net.accept_until(listener, deadline)
    let accepted = match Net.accept_status(&server) {
        Connected => true, AcceptTimedOut => false, AcceptRetryable(_) => false, AcceptFailed(_) => false,
    }
    let exchanged = accepted and send_one(&mutable client, &"v", deadline)
        and receive_one(&mutable server, 'v', deadline)
        and send_one(&mutable server, &"6", deadline)
        and receive_one(&mutable client, '6', deadline)
    let server_closed = Net.close_stream(server)
    let client_closed = Net.close_stream(client)
    exchanged and server_closed and client_closed
}

function loopback(ipv6: Bool, deadline: UInt64) -> Bool imports Net = Tcp effects { host_io } {
    let mutable listener = if ipv6 {
        Net.listen_ipv6(Net.ipv6(0, 1, 0), 0)
    } else {
        Net.listen_ipv4(Net.ipv4(127, 0, 0, 1), 0)
    }
    let port = Net.local_port(&listener)
    let okay = Net.listener_open(&listener) and port != 0
        and Net.listener_error(&listener) == 0 and exchange(&mutable listener, ipv6, port, deadline)
    let closed = Net.close_listener(listener)
    okay and closed
}

function main() -> UInt8 imports Time = Clock effects { host_io } {
    let now = match Time.monotonic_nanoseconds() {
        Reading(value) => value, ClockUnavailable => { return 1 },
    }
    if now > 18446744068709551615 { return 1 }
    let deadline = now + 5000000000
    if loopback(true, deadline) == false { return 2 }
    if loopback(false, deadline) == false { return 3 }
    0
}
"#;

#[test]
fn both_compilers_run_dual_family_loopback_and_check_ipv6_adapters() {
    let fixture = Fixture::new();
    let c0 = Path::new(env!("CARGO_BIN_EXE_truss"));
    let c1 = fixture.stage_one();
    let package = fixture.0.join("tcp-ipv6");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    fs::write(package.join("main.truss"), SOURCE).unwrap();
    compiler_package::copy_dependencies(&package);

    let live = match TcpListener::bind((Ipv6Addr::LOCALHOST, 0)) {
        Ok(_) => true,
        Err(error) if error.kind() == io::ErrorKind::PermissionDenied => {
            eprintln!("IPv6 loopback permission unavailable. Checking compiler output.");
            false
        }
        Err(error) => panic!("bind IPv6 test listener: {error}"),
    };
    let mut lock = None;
    for compiler in [c0, c1.as_path()] {
        let invoke = |args: &[&str]| {
            bounded_output(
                Command::new(compiler)
                    .env("PATH", "/nonexistent")
                    .current_dir(&package)
                    .args(args),
            )
        };
        succeed(invoke(&["lock"]));
        let pinned = fs::read(package.join("package.lock")).unwrap();
        if let Some(expected) = &lock {
            assert_eq!(expected, &pinned);
        }
        lock = Some(pinned);
        succeed(invoke(&["build"]));
        succeed(invoke(&["check", "--replay-only"]));
        let image = package.join("build/aarch64-apple-darwin/tcp-ipv6");
        if live {
            succeed(bounded_output(&mut Command::new(&image)));
            eprintln!("{} completed both socket exchanges", compiler.display());
        }
        if compiler == c1 {
            let report = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            for family in ["ipv4", "ipv6"] {
                for operation in ["bind", "connect", "getsockname"] {
                    let premise = format!("darwin.libSystem.{operation}.{family}-address.v1");
                    assert!(report.contains(&premise), "{report}");
                }
            }
        }
    }
}
