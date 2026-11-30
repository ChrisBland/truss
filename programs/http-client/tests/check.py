"""Build or run the HTTP client against cleartext and TLS loopback peers."""

import argparse
import os
import contextlib
import json
from runpy import run_path
import socket
import ssl
import struct
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from shutil import copy2


PROGRAM = Path(__file__).resolve().parents[1]
LIBRARY = PROGRAM.parents[1] / "library"
AUTHORITY = "test.example:8080"
TARGET = "/a%20b?k=1"
PROOF_TIMEOUT = 900


def arguments(port, method="get", target=TARGET, authority=AUTHORITY, timeout=2000,
              address="127.0.0.1"):
    return [method, address, str(port), target, authority, str(timeout)]


def receive_request(connection):
    raw = bytearray()
    while b"\r\n\r\n" not in raw:
        data = connection.recv(4096)
        assert data, "client closed before writing a complete head"
        raw += data
        assert len(raw) < 8192
    return bytes(raw)


def exchange(binary, fragments, *, method="get", target=TARGET, timeout=2000, hold_open=False, reset=False,
             stdout=subprocess.PIPE, stdout_limit=None, ipv6=False, delay=0, hostname=None, authority=None,
             tls=None, ca_file=None, reject=False):
    received = []
    errors = []
    family, loopback = (socket.AF_INET6, "::1") if ipv6 else (socket.AF_INET, "127.0.0.1")
    with socket.socket(family, socket.SOCK_STREAM) as listener:
        if ipv6 and hostname:
            # Reserve a port free in both families, then release IPv4 so it refuses connects.
            with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as unused_ipv4:
                unused_ipv4.bind(("127.0.0.1", 0))
                listener.bind((loopback, unused_ipv4.getsockname()[1]))
        else:
            listener.bind((loopback, 0))
        listener.listen(1)
        listener.settimeout(4)
        port = listener.getsockname()[1]
        if authority is None:
            authority = f"[::1]:{port}" if ipv6 and not hostname else AUTHORITY

        def reply(connection):
            received.append(receive_request(connection))
            for index, fragment in enumerate(fragments):
                if index and delay:
                    time.sleep(delay)
                connection.sendall(fragment)
            if hold_open:
                assert connection.recv(1) == b"", "unexpected bytes after request"
            elif reset:
                connection.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
            elif tls:
                with contextlib.suppress(ssl.SSLError, ConnectionResetError):
                    connection.unwrap().close()
            else:
                connection.shutdown(socket.SHUT_WR)

        def serve():
            try:
                connection, _ = listener.accept()
                with connection:
                    connection.settimeout(4)
                    if delay:
                        connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                    if not tls:
                        reply(connection)
                        return
                    try:
                        stream = tls.wrap_socket(connection, server_side=True)
                    except (ssl.SSLError, ConnectionResetError):
                        if not reject:
                            raise
                        return
                    with stream:
                        if reject:
                            assert stream.recv(1) == b"", "rejected peer received application data"
                        else:
                            reply(stream)
            except Exception as error:
                errors.append(error)

        worker = threading.Thread(target=serve)
        worker.start()
        options = ["--tls"] if tls else []
        if ca_file is not None:
            options += ["--ca-file", ca_file]
        command = [binary, *options, *arguments(port, method=method, target=target, timeout=timeout,
                                                address=hostname or loopback, authority=authority)]
        if stdout_limit is not None:
            launcher = """import os, resource, signal, sys
signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
limit = int(sys.argv[1])
resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
os.execv(sys.argv[2], sys.argv[2:])
"""
            command = [sys.executable, "-c", launcher, str(stdout_limit), *command]
        try:
            result = subprocess.run(command, stdout=stdout, stderr=subprocess.PIPE, timeout=5)
        finally:
            worker.join(timeout=5)
        assert not worker.is_alive(), "peer did not exit"
        assert not errors, (errors, result.returncode, result.stderr)
    request = (f"{method.upper()} {target} HTTP/1.1\r\nHost: {authority}\r\n"
               "Connection: close\r\n\r\n").encode("ascii")
    assert received == ([] if reject else [request]), received
    return result


def verify_exchange(binary, wire, expected, *, status=0, message=b"", **kwargs):
    result = exchange(binary, wire, **kwargs)
    assert result.returncode == status, (status, result.returncode, result.stderr)
    assert result.stdout == expected, (len(expected), len(result.stdout or b""))
    if status == 0:
        assert result.stderr == b"", result.stderr
    else:
        assert message in result.stderr, result.stderr


def test(binary):
    fixed = b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n"
    chunked = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
    verify_exchange(binary, [fixed[:27], fixed[27:] + b"12", b"345"], b"12345", hold_open=True)
    verify_exchange(binary, [fixed[:2], fixed[2:]], fixed, method="head", hold_open=True)
    verify_exchange(binary, [b"HTTP/1.1 204 No Content\r\n\r\n"], b"", hold_open=True)
    verify_exchange(binary, [b"HTTP/1.0 200 OK\r\n\r\n", b"data"], b"data")
    reset = exchange(binary, [b"HTTP/1.0 200 OK\r\n\r\npartial"], reset=True)
    assert reset.returncode == 3 and b"TCP connection" in reset.stderr, reset
    verify_exchange(binary, [b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\n\r\n", fixed + b"abcde"],
                    b"abcde", hold_open=True)
    payload = bytes(range(256)) * 91
    wire = (b"5;name=value\r\nhello\r\n" + f"{len(payload):x}".encode("ascii") + b"\r\n" + payload
            + b"\r\n0\r\nDigest: value\r\n\r\n")
    chunks = [wire[index:index + 997] for index in range(0, len(wire), 997)]
    verify_exchange(binary, [chunked, *chunks], b"hello" + payload, hold_open=True)
    verify_exchange(binary, [fixed + b"12"], b"12", status=7, message=b"ended before")
    verify_exchange(binary, [chunked + b"1\r\na\r\n0\r\n"], b"a", status=7, message=b"ended before")
    verify_exchange(binary, [b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Length: 1\r\n\r\n"],
                    b"", status=5, message=b"Malformed or unsupported", hold_open=True)
    verify_exchange(binary, [chunked + b"1\r\nab"], b"a", status=5, message=b"Malformed or unsupported")
    verify_exchange(binary, [b"HTTP/1.1 200 OK\r\nContent-Length: 67108865\r\n\r\n"],
                    b"", status=6, message=b"exceeded", hold_open=True)
    verify_exchange(binary, [b"HTTP/1.1 103 Early Hints\r\n\r\n" * 9], b"",
                    status=6, message=b"exceeded", hold_open=True)
    verify_exchange(binary, [b"HTTP/1.1 200 OK\r\nX: " + b"a" * 16384 + b"\r\n\r\n"], b"",
                    status=6, message=b"exceeded")
    head_prefix = b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nX-Test: "
    fits = head_prefix + b"a" * (16384 - len(head_prefix) - 4) + b"\r\n\r\n"
    verify_exchange(binary, [fits[:-1], fits[-1:]], b"", delay=0.015, hold_open=True)
    overflow = fits[:-4] + b"a" + b"\r\n\r\n"
    verify_exchange(binary, [overflow[:16381], overflow[16381:]], b"",
                    status=6, message=b"exceeded", delay=0.015, hold_open=True)
    last_chunk = b"0;x=" + b"a" * (1024 - 6)
    verify_exchange(binary, [chunked, last_chunk + b"\r", b"\n\r\n"], b"",
                    delay=0.015, hold_open=True)
    verify_exchange(binary, [chunked, last_chunk, b"a\r\n\r\n"], b"",
                    status=6, message=b"exceeded", delay=0.015, hold_open=True)
    verify_exchange(binary, [b"HTTP/1.1 404 Not Found\r\nContent-Length: 3\r\n\r\n404"],
                    b"404", status=9, message=b"error status", hold_open=True)
    verify_exchange(binary, [fixed[:-1]], b"", status=4, message=b"deadline", timeout=250, hold_open=True)
    verify_exchange(binary, [fixed + b"12"], b"12", status=4, message=b"deadline", timeout=250, hold_open=True)
    verify_exchange(binary, [chunked[:-1], chunked[-1:] + b"3\r\na", b"bc\r", b"\n0\r\n\r\n"],
                    b"abc", ipv6=True, delay=0.020, hold_open=True)
    verify_exchange(binary, [fixed[:20], fixed[20:] + b"12"], b"12", status=4, message=b"deadline",
                    ipv6=True, delay=0.020, timeout=250, hold_open=True)
    verify_exchange(binary, [fixed, b"12345"], b"12345", hostname="localhost", hold_open=True)
    verify_exchange(binary, [fixed, b"12345"], b"12345", hostname="localhost", ipv6=True, hold_open=True)

    with open("/dev/null", "rb") as closed_output:
        result = exchange(binary, [fixed + b"12345"], stdout=closed_output, hold_open=True)
        assert result.returncode == 8 and b"Could not write" in result.stderr, result

    for response, prefix in ((fixed + b"A\0BCD", b"A\0B"),
                             (chunked + b"2\r\nhi\r\n5\r\nworld\r\n0\r\n\r\n", b"hiw")):
        with tempfile.TemporaryFile() as partial_output:
            result = exchange(binary, [response], stdout=partial_output, stdout_limit=3, hold_open=True)
            partial_output.seek(0)
            assert (result.returncode, partial_output.read()) == (8, prefix), result
            assert b"Could not write" in result.stderr, result

    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as unused:
        unused.bind(("127.0.0.1", 0))
        refused_port = unused.getsockname()[1]
    result = subprocess.run([binary, *arguments(refused_port)], capture_output=True, timeout=4)
    assert result.returncode == 3 and b"TCP connection" in result.stderr, result

    for args in ([], arguments(1, method="post"), arguments(1, authority="bad host"),
                 arguments(1, target="/\r\nX: bad"), arguments(65536), arguments(1, timeout=0),
                 arguments(1, address="127.0.0.256"), arguments(1, address="::1::2"),
                 arguments(1, address="::1%4294967296"), arguments(1, address="local/host"),
                 arguments(1, address="a" * 254)):
        result = subprocess.run([binary, *args], capture_output=True, timeout=4)
        assert result.returncode == 2 and not result.stdout and b"Usage:" in result.stderr, (args, result)
    print("HTTP client literal and hostname loopback and CLI cases passed")


def test_tls(binary):
    fixture = run_path(str(LIBRARY / "network/tls/tests/check.py"))
    fixed = b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n"
    with tempfile.TemporaryDirectory(prefix="truss-https-loopback-") as directory:
        root = Path(directory)
        certs = fixture["certificates"](root)
        trusted, ca_file = certs["localhost"], root / "root.pem"
        # The HTTP authority is deliberately unrelated to the validated peer.
        verify_exchange(binary, [fixed[:18], fixed[18:] + b"12", b"345"], b"12345",
                        tls=trusted, ca_file=ca_file, hostname="localhost", delay=0.020, hold_open=True)
        verify_exchange(binary, [fixed], fixed, tls=trusted, ca_file=ca_file, ipv6=True,
                        method="head", hold_open=True)
        verify_exchange(binary, [fixed + b"12"], b"12", tls=trusted, ca_file=ca_file,
                        hold_open=True, timeout=250, status=4, message=b"deadline")
        verify_exchange(binary, [fixed + b"12"], b"12", tls=trusted, ca_file=ca_file,
                        status=7, message=b"ended before")
        verify_exchange(binary, [], b"", tls=certs["wrong.example"], ca_file=ca_file,
                        hostname="localhost", authority="wrong.example", reject=True,
                        status=10, message=b"TLS peer certificate or identity")
        verify_exchange(binary, [], b"", tls=trusted, hostname="localhost", reject=True,
                        status=10, message=b"TLS peer certificate or identity")
    print("HTTP client authenticated TLS, peer identity, and framing cases passed")


def check_window_contract(compiler, package):
    wire = package / "wire.truss"
    lock = package / "package.lock"
    source = wire.read_text()
    approved = lock.read_bytes()

    def check_source(candidate, *options):
        try:
            wire.write_text(candidate)
            subprocess.run([compiler, "lock", package], check=True, timeout=90)
            return subprocess.run([compiler, "check", package, *options],
                                  capture_output=True, timeout=PROOF_TIMEOUT)
        finally:
            wire.write_text(source)
            lock.write_bytes(approved)

    mutations = (
        ("transfer.decoded = step.consumed", "transfer.decoded = step.payload"),
        ("transfer.consumed = step.consumed", "transfer.consumed = step.payload"),
        ("transfer.acknowledged = written", "transfer.acknowledged = step.payload"),
        ("            if eof { return BodyDone(InvalidResponse) }\n", ""),
        ("if count == 0 or count > capacity {", "if count == 0 {"),
    )
    for original, altered in mutations:
        assert source.count(original) == 1, original
        rejected = check_source(source.replace(original, altered))
        assert rejected.returncode != 0 and b"budget" not in rejected.stderr, (original, rejected)
        assert any(reason in rejected.stderr for reason in (b"postcondition", b"proof obligation", b"assertion")), (
            original, rejected,
        )

    # Check the call operands in a transient copy so a failed window relation
    # reports its specific assertion before the full head contract is explored.
    head_calls = """    let step = H.append_head(head, cursor, &input[first..window.last])
    B.discard(window, step.consumed)
    step
}"""
    checked_head_calls = """    let offered_first: UInt64 = first
    proof { assert offered_first == window.first }
    let step = H.append_head(head, cursor, &input[offered_first..window.last])
    discard_parsed_head(window, step.consumed)
    step
}

function discard_parsed_head(window: &mutable B.BufferWindow, consumed: UInt64)
    -> () imports B = BufferedBytes effects { read(window), write(window) }
    requires window.first <= window.last and consumed <= window.last - window.first
    ensures window.first == old(window.first) + consumed and window.last == old(window.last)
    terminates
{
    let discarded = consumed
    proof { assert discarded == consumed }
    B.discard(window, discarded)
}"""
    assert source.count(head_calls) == 1, head_calls
    accepted = check_source(source.replace(head_calls, checked_head_calls))
    assert accepted.returncode == 0, accepted
    zero_origin = checked_head_calls.replace("let offered_first: UInt64 = first", "let offered_first: UInt64 = 0")
    zero_origin = zero_origin.replace("input[offered_first..window.last]", "input[offered_first..window.last - first]")
    under_discard = checked_head_calls.replace(
        "let discarded = consumed", "let discarded = if consumed > 0 { consumed - 1 } else { 0 }",
    )
    for variant, function, expected in (
        (zero_origin, "append_response_head", "assert offered_first == window.first"),
        (under_discard, "discard_parsed_head", "assert discarded == consumed"),
    ):
        rejected = check_source(source.replace(head_calls, variant), "--diagnostic-format=json")
        assert rejected.returncode != 0, rejected
        diagnostic = json.loads(rejected.stderr)
        assert diagnostic["code"] == "proof.assertion" and (
            diagnostic["goal"] == expected
            or (diagnostic["goal"] is None and f"{function}:" in diagnostic["message"])
        ), rejected


def with_tls_preflight(source):
    assert source.count("function main(") == 1
    preflight = (PROGRAM / "tests" / "tls-preflight.truss").read_text()
    return source.replace("function main(", "function run_fixture(", 1) + "\n" + preflight


def check_head_handoff(package, build):
    main = package / "main.truss"
    approved = main.read_bytes()
    entry = PROGRAM / "tests" / "head-window" / "main.truss"
    try:
        main.write_text(with_tls_preflight(entry.read_text()))
        image = build("head-handoff")
        subprocess.run([image], check=True, timeout=10)
    finally:
        main.write_bytes(approved)
    print("HTTP client preserved both response boundaries and the unread tail across 57 splits")


def check_body_handoff(compiler, package, build):
    main = package / "main.truss"
    approved = main.read_bytes()
    lock = package / "package.lock"
    approved_lock = lock.read_bytes()
    source = (PROGRAM / "tests" / "body-handoff" / "main.truss").read_text()
    transition = (
        "    if complete_body_step(input, window, body, line, transfer) != AdvanceComplete { return false }\n"
        "    let start = window.first\n"
    )
    assert source.count(transition) == 1
    boundary = "assert to_natural(start) == to_natural(previous) + to_natural(transfer.consumed)"
    check_boundary = f"    proof {{ {boundary} }}\n"
    source = source.replace(transition, "    let previous = window.first\n" + transition + check_boundary)
    stale = source.replace(transition, transition.replace(
        "    let start = window.first\n", "    window.first = previous\n    let start = window.first\n",
    ))
    exact = stale.index("\n        and (if result {", stale.index("function start_next_on_body_end("))
    body = stale.index("\n{", exact)
    bounds_only = (stale[:exact] + stale[body:]).replace(check_boundary, "")
    try:
        main.write_text(with_tls_preflight(source))
        image = build("body-handoff")
        subprocess.run([image], check=True, timeout=10)
        main.write_text(bounds_only)
        subprocess.run([compiler, "check", package], check=True, timeout=PROOF_TIMEOUT)
        main.write_text(stale)
        rejected = subprocess.run([compiler, "check", package, "--diagnostic-format=json"],
                                  capture_output=True, timeout=PROOF_TIMEOUT)
        assert rejected.returncode != 0, rejected
        diagnostic = json.loads(rejected.stderr)
        assert diagnostic["code"] == "proof.assertion" and (
            diagnostic["goal"] == boundary
            or (diagnostic["goal"] is None and "start_next_on_body_end:" in diagnostic["message"])
        ), rejected
        assert lock.read_bytes() == approved_lock
    finally:
        main.write_bytes(approved)
    print("HTTP client preserved the exact next-head boundary after a completed chunked body")


def test_two_responses(image, admitted=False):
    head = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
    first = head + b"2;x=1\r\nab\r\n0\r\nX-End: value\r\n\r\n"
    second = head + b"3\r\nxyz\r\n0\r\n\r\n"
    wire = first + second
    cuts = (len(head) - 1, len(head) + 5, len(first) - 1, len(first) + 7, len(wire) - 1)
    fragments = [wire[a:b] for a, b in zip((0, *cuts), (*cuts, len(wire)))]
    verify_exchange(image, [wire], b"abxyz", hold_open=True)
    verify_exchange(image, fragments, b"abxyz", ipv6=True, delay=0.015, hold_open=True)
    verify_exchange(image, [first, second[:9]], b"ab", status=7, message=b"ended before",
                    target="/truncated" if admitted else TARGET)
    with tempfile.TemporaryFile() as output:
        result = exchange(image, [first, second], stdout=output, stdout_limit=3, hold_open=True,
                          target="/short" if admitted else TARGET)
        output.seek(0)
        assert (result.returncode, output.read()) == (8, b"abx"), result
        assert b"Could not write" in result.stderr, result

    certificates = run_path(str(LIBRARY / "network/tls/tests/check.py"))["certificates"]
    with tempfile.TemporaryDirectory(prefix="truss-two-response-tls-") as directory:
        root = Path(directory)
        verified_peer = certificates(root)["localhost"]
        verify_exchange(image, fragments, b"abxyz", tls=verified_peer, ca_file=root / "root.pem",
                        hostname="localhost", delay=0.015, hold_open=True)
    if admitted:
        verify_exchange(image, [b"X" + wire[1:]], b"", status=5, message=b"Malformed")
        with tempfile.TemporaryFile() as output:
            result = exchange(image, [first, second], stdout=output, stdout_limit=3, hold_open=True)
            output.seek(0)
            assert (result.returncode, output.read()) == (5, b"abx"), result


def check_two_live_reads(package, build):
    main = package / "main.truss"
    fixture = package / "two-live-responses.truss"
    approved = main.read_text()
    single = "stream = fetch_response(stream, method, deadline, &mutable outcome)"
    assert approved.count(single) == 1
    try:
        copy2(PROGRAM / "tests" / "fixed-response" / "live-two-responses.truss", fixture)
        replacement = """let mutable receipt = LiveTwoChunked { first_end: 0, second_start: 0,
        committed: 0, logical: 0, published: 0, exchange_published: 0 }
        stream = with_erased(fetch_two_chunked_responses(stream, method, deadline, &mutable outcome, &mutable receipt),
            erased_out(transcript))"""
        main.write_text(approved.replace(single, replacement))
        image = build("two-response-client")

        test_two_responses(image)
    finally:
        main.write_text(approved)
        fixture.unlink(missing_ok=True)
    print("HTTP client preserved the live boundary and acknowledged output through two responses")


def check_admitted_two_live_reads(package, build):
    fixture = PROGRAM / "tests" / "fixed-response"
    main = package / "main.truss"
    approved = main.read_text()
    single = "stream = fetch_response(stream, method, deadline, &mutable outcome)"
    assert approved.count(single) == 1
    sources = (
        "chunk-delivery", "chunk-follow-receives", "chunk-history-handoff",
        "chunk-line", "chunk-live-transport", "chunk-next-head", "chunk-receive-line",
        "chunk-receive-payload", "chunk-receive-schedule", "chunk-receive-separator",
        "chunk-write-limit", "frames", "live-admitted-pair", "live-admitted-wire",
        "live-chunk-step", "paired-chunk-body", "paired-chunk-line",
    )
    for name in sources:
        copy2(fixture / f"{name}.truss", package)
    main.write_text(approved.replace(
        single, "stream = check_verified_pair(stream, request, deadline, &mutable outcome)"))
    image = build("admitted-two-response-client")
    test_two_responses(image, admitted=True)
    print("HTTP client live receipts agreed with the modeled receive schedule")


def prepare_package(bootstrap, package, fixture=PROGRAM):
    package.mkdir()
    directories = (PROGRAM,) if fixture == PROGRAM else (PROGRAM, fixture)
    for directory in directories:
        for source in directory.glob("*.truss"):
            copy2(source, package)
    copy2(fixture / "package.lock", package)
    subprocess.run(
        [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", package],
        check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=180,
    )


def check_package_fixtures(compiler, bootstrap, root, adapter, build_native):
    for name in ("reference-identity", "head-window", "head-assembly", "two-messages", "body-handoff", "fixed-response"):
        package = root / name
        prepare_package(bootstrap, package, PROGRAM / "tests" / name)
        entry = package / "main.truss"
        entry.write_text(with_tls_preflight(entry.read_text()))
        image = build_native(compiler, bootstrap, package, adapter, "case", timeout=PROOF_TIMEOUT)
        result = subprocess.run([image], check=True, capture_output=True, timeout=10)
        if name == "two-messages":
            assert result.stdout == b"ABCDxy" * 111 and not result.stderr, result
        print(f"HTTP client managed fixture passed: {name}", flush=True)


def replay_tls_provider(compiler, bootstrap, root):
    provider = LIBRARY / "network/tls/tcp"
    package = root / "tls-provider"
    (package / "macos").mkdir(parents=True)
    for relative in ("package.truss", "package.lock", "macos/package.truss", "macos/package.proof", "macos/tcp_tls.truss"):
        copy2(provider / relative, package / relative)
    subprocess.run(
        [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", package],
        check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=180,
    )
    for stage in dict.fromkeys((bootstrap, compiler)):
        subprocess.run([stage, "proof", "check", "--target", "aarch64-apple-darwin", package],
                       check=True, timeout=PROOF_TIMEOUT)


def build_check(compiler, bootstrap, adapter, replay):
    with tempfile.TemporaryDirectory(prefix="truss-http-client-loopback-") as temp:
        root = Path(temp)
        package = root / "app"
        prepare_package(bootstrap, package)
        build_native = run_path(str(LIBRARY / "network/tls/tests/check.py"))["build_rustls_image"]

        def build(name):
            return build_native(compiler, bootstrap, package, adapter, name, timeout=PROOF_TIMEOUT)

        image = build("http-client")
        if replay:
            replay_tls_provider(compiler, bootstrap, root)
            check_package_fixtures(compiler, bootstrap, root, adapter, build_native)
            check_window_contract(compiler, package)
        test(image)
        test_tls(image)
        if replay:
            check_head_handoff(package, build)
            check_body_handoff(compiler, package, build)
            check_two_live_reads(package, build)
            check_admitted_two_live_reads(package, build)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--binary", type=Path)
    source.add_argument("--compiler", type=Path)
    parser.add_argument("--bootstrap", type=Path, help="stage dependencies and verify the managed native build")
    parser.add_argument("--adapter", type=Path, help="approved libtruss-tls-engine.dylib for --compiler")
    parser.add_argument("--replay", action="store_true", help="replay provider proofs and run the managed Truss fixtures")
    args = parser.parse_args()
    if args.binary:
        test(args.binary.resolve())
        test_tls(args.binary.resolve())
    else:
        if not args.adapter:
            parser.error("--compiler requires --adapter")
        bootstrap = (args.bootstrap or args.compiler).resolve(strict=True)
        build_check(args.compiler.resolve(strict=True), bootstrap, args.adapter.resolve(strict=True), args.replay)
