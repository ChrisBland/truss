use super::*;
use std::io::{Read, Write};
use std::net::{Ipv4Addr, TcpListener};
use std::thread;
use std::time::{Duration, Instant};

const MANIFEST: &str = r#"package "tcp-connect" {
    requires Tcp from "truss/network/tcp" version "1.0.0"
    requires Clock from "truss/system/clock" version "1.0.0"
    bind Tcp to provider "truss/network/tcp/system" version "1.0.0"
    bind Clock to provider "truss/system/clock/system" version "1.0.0"
}"#;

const APPLICATION: &str = r#"
function exchange(stream: &mutable Net.Stream, deadline: UnsignedWord) -> Bool
    imports Net = Tcp effects { host_io, read(stream), write(stream) }
{
    let sent = match Net.send_until(stream, &"t", deadline) {
        Transferred(count) => count == 1, PeerClosed => false,
        TransferTimedOut => false, TransferFailed(_) => false,
    }
    if sent == false { return false }
    let mutable response: [UInt8; 1] = [0]
    let received = match Net.receive_until(stream, &mutable response, deadline) {
        Transferred(count) => count == 1, PeerClosed => false,
        TransferTimedOut => false, TransferFailed(_) => false,
    }
    received and response[0] == 'r'
}

function main() -> UInt8 imports Net = Tcp, Time = Clock effects { host_io, read_stdin } {
    let address = Net.ipv4(127, 0, 0, 1)
    let high = read_byte()
    let low = read_byte()
    if high >= 256 or low >= 256 { return 1 }
    let port = UInt16(high) * 256 + UInt16(low)
    let expired = Net.connect_ipv4(address, port, 0)
    let timed_out = match Net.connect_status(&expired) {
        ConnectionOpened => false, ConnectTimedOut => true, ConnectFailed(_) => false,
    }
    let expired_open = Net.stream_open(&expired)
    let expired_closed = Net.close_stream(expired)
    if timed_out == false or expired_open or expired_closed == false { return 2 }

    let now = match Time.monotonic_nanoseconds() {
        Reading(value) => value, ClockUnavailable => { return 3 },
    }
    if now > 18446744068709551615 { return 3 }
    let deadline = now + 5000000000
    let mutable stream = Net.connect_ipv4(address, port, deadline)
    let connected = match Net.connect_status(&stream) {
        ConnectionOpened => true, ConnectTimedOut => false, ConnectFailed(_) => false,
    }
    let exchanged = connected and Net.stream_open(&stream) and exchange(&mutable stream, deadline)
    let closed = Net.close_stream(stream)
    if exchanged == false or closed == false { return 4 }

    let refused = Net.connect_ipv4(address, port, deadline)
    let expected_error = match Net.connect_status(&refused) {
        ConnectionOpened => false, ConnectTimedOut => false, ConnectFailed(code) => code == 61,
    }
    let refused_open = Net.stream_open(&refused)
    let refused_closed = Net.close_stream(refused)
    if expected_error and refused_open == false and refused_closed { 0 } else { 5 }
}
"#;

fn exercise(image: &Path, listener: TcpListener) {
    let input = image.with_extension("port");
    fs::write(&input, listener.local_addr().unwrap().port().to_be_bytes()).unwrap();
    listener.set_nonblocking(true).unwrap();
    let peer = thread::spawn(move || {
        let until = Instant::now() + Duration::from_secs(10);
        let mut stream = loop {
            match listener.accept() {
                Ok((stream, _)) => break stream,
                Err(error)
                    if error.kind() == io::ErrorKind::WouldBlock && Instant::now() < until =>
                {
                    thread::sleep(Duration::from_millis(5));
                }
                Err(error) => panic!("accept test client: {error}"),
            }
        };
        drop(listener);
        // Darwin's accepted socket inherits the listener's nonblocking mode.
        stream.set_nonblocking(false).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        stream
            .set_write_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        let mut request = [0];
        stream.read_exact(&mut request).unwrap();
        assert_eq!(&request, b"t");
        stream.write_all(b"r").unwrap();
    });
    succeed(
        Command::new(image)
            .stdin(File::open(&input).unwrap())
            .output()
            .unwrap(),
    );
    peer.join().unwrap();
}

#[test]
fn both_compilers_connect_with_deadline_and_distinguish_refusal() {
    let fixture = Fixture::new();
    let stage_one = fixture.stage_one();
    let package = fixture.0.join("client");
    fs::create_dir(&package).unwrap();
    fs::write(package.join("package.truss"), MANIFEST).unwrap();
    fs::write(package.join("main.truss"), APPLICATION).unwrap();
    compiler_package::copy_dependencies(&package);
    succeed(provider_cli(&package, "lock", &[]));
    for (name, compiler) in [
        ("client-rust", Path::new(env!("CARGO_BIN_EXE_truss"))),
        ("client-truss", stage_one.as_path()),
    ] {
        let image = fixture.0.join(name);
        succeed(
            Command::new(compiler)
                .env("PATH", "/nonexistent")
                .current_dir(&package)
                .args(["build", "-o"])
                .arg(&image)
                .output()
                .unwrap(),
        );
        match TcpListener::bind((Ipv4Addr::LOCALHOST, 0)) {
            Ok(listener) => exercise(&image, listener),
            Err(error) if error.kind() == io::ErrorKind::PermissionDenied => {
                eprintln!("Loopback permission unavailable. Checking compiler output.");
            }
            Err(error) => panic!("bind test listener: {error}"),
        }
        if compiler == stage_one {
            let report = String::from_utf8(succeed(provider_cli(
                &package,
                "verify",
                &["--host".as_ref(), "--image".as_ref(), image.as_os_str()],
            )))
            .unwrap();
            for premise in [
                "darwin.libSystem.connect.ipv4-address.v1",
                "darwin.libSystem.getsockopt.socket-error.v1",
            ] {
                assert!(report.contains(premise), "{report}");
            }
        }
    }
}
