"""Drive the staged Truss HTTPS application against the local PostgreSQL fixture."""

from contextlib import ExitStack, contextmanager
import http.client
import json
import os
from pathlib import Path
import select
import socket
import ssl
import subprocess
import sys
import time


def tls_context(certificates, root):
    context = ssl.create_default_context(cafile=str(certificates / root))
    context.minimum_version = ssl.TLSVersion.TLSv1_3
    context.set_alpn_protocols(["http/1.1"])
    return context


def connect(port, context, *, strict_close=False):
    with socket.create_connection(("127.0.0.1", port), timeout=5) as sock:
        return context.wrap_socket(sock, server_hostname="fixture.local", suppress_ragged_eofs=not strict_close)


def exchange(context, port, method, path, fragments=(), length=None, fields=(), *, wait_for_close=False):
    if length is None:
        length = sum(map(len, fragments))
    headers = "".join(f"{name}: {value}\r\n" for name, value in fields)
    head = (f"{method} {path} HTTP/1.1\r\nHost: fixture.local\r\n"
            f"{headers}Content-Length: {length}\r\n\r\n").encode("ascii")
    with connect(port, context) as stream:
        assert stream.version() == "TLSv1.3"
        assert stream.selected_alpn_protocol() == "http/1.1"
        stream.sendall(head)
        for fragment in fragments:
            stream.sendall(fragment)
        with http.client.HTTPResponse(stream, method=method) as reply:
            reply.begin()
            body = reply.read()
            if wait_for_close:
                assert reply.headers["Connection"] == "close"
                assert stream.recv(1) == b"", "HTTPS peer remained open after the completed response"
            return reply.status, reply.headers, body


class Service:
    def __init__(self, executable, database_port, password, certificates, database_certificates,
                 database_name='fixture.local', database_root='trusted.pem',
                 error_output=subprocess.PIPE):
        self.process = subprocess.Popen(
            [executable, certificates / "server.pem", certificates / "server.key"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=error_output, env={},
        )
        self.error_output = error_output
        self.records = None
        try:
            target = b"\n".join([
                b"127.0.0.1", database_port.encode("ascii"), database_name.encode("ascii"),
                os.fsencode(database_certificates / database_root),
                b"truss_client", b"truss_provider", password,
            ])
            self.process.stdin.write(target)
            self.process.stdin.close()
            readable, _, _ = select.select([self.process.stdout], [], [], 10)
            if not readable:
                raise TimeoutError("listener failed to announce a port")
            line = self.process.stdout.readline()
            if not line.strip().isdigit():
                raise RuntimeError(f"invalid listener announcement {line!r}")
            self.port = int(line)
            assert 0 < self.port <= 65535
        except BaseException:
            self.stop(check_status=False)
            raise

    def __enter__(self):
        return self

    def __exit__(self, kind, value, traceback):
        self.stop(check_status=kind is None)

    def stop(self, check_status=True):
        try:
            if self.process.poll() is None:
                self.process.terminate()
            try:
                status = self.process.wait(timeout=6)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()
                raise
            readable, _, _ = select.select([self.process.stdout], [], [], 3)
            if not readable:
                raise TimeoutError("a child retained the service output after shutdown")
            residual_output = self.process.stdout.read(1)
            self.records = self.process.stderr.read() if self.process.stderr is not None else None
            if check_status:
                assert status == 0 and not residual_output, (status, residual_output, self.records)
        finally:
            for pipe in (self.process.stdin, self.process.stdout, self.process.stderr):
                if pipe is not None:
                    pipe.close()


def expect_outcomes(service, statuses):
    records = service.records
    expected = []
    for status in statuses:
        level = "error" if status >= 500 else "warn" if status >= 400 else "info"
        event = {"level": level, "msg": "web-database response",
                 "fields": [["status", status], ["delivered", True]]}
        expected.append(json.dumps(event, separators=(",", ":")).encode("ascii") + b"\n")
    lines = records.splitlines(keepends=True)
    assert all(len(line) <= 128 for line in lines)
    assert lines == expected, records


def expect_closed(port):
    try:
        with socket.create_connection(("127.0.0.1", port), timeout=2):
            raise AssertionError("listener survived SIGTERM")
    except ConnectionRefusedError:
        pass


def check_form(context, port, expected):
    boundary = "truss-counter-0123456789abcdefghijklm"
    content_type = f'Multipart/Form-Data; boundary="{boundary}"'
    body = (f"--{boundary}\r\nContent-Disposition: form-data; name=\"value\"\r\n\r\n"
            f"9223372036854775807\r\n--{boundary}--\r\n").encode("ascii")
    status, headers, result = exchange(
        context, port, "POST", "/counter", (body[:31], body[31:106], body[106:]),
        fields=(("cOnTeNt-TyPe", content_type),),
    )
    assert status == 200 and headers.get_content_type() == "application/json" and result == expected, (
        status, result,
    )

    duplicate_boundary = content_type + f"; boundary={boundary}"
    for fields, payload in (
        ((("Content-Type", duplicate_boundary),), body),
        ((("Content-Type", content_type), ("Content-Type", content_type)), b'{"value":3}'),
        ((("Content-Type", content_type),), body.replace(b'name="value"', b'name="other"')),
        ((("Content-Type", content_type),), body + b"trailing"),
    ):
        status, _, result = exchange(context, port, "POST", "/counter", (payload,), fields=fields)
        assert status == 400 and result == b"invalid counter\n", (status, result)
    status, _, result = exchange(
        context, port, "POST", "/counter", length=513, fields=(("Content-Type", content_type),),
    )
    assert status == 413 and result == b"invalid HTTP request\n", (status, result)


def check_commit_faults(context, port, persisted):
    for value, expected_status, expected_body in (
        (902, 500, b"database failure\n"),
        (901, 503, b"database outcome unknown\n"),
    ):
        payload = json.dumps({"value": value}, separators=(",", ":")).encode("ascii")
        status, headers, body = exchange(context, port, "POST", "/counter", (payload,))
        assert (status, headers.get_content_type(), body) == (expected_status, "text/plain", expected_body), (
            status, body,
        )
        status, _, body = exchange(context, port, "GET", "/counter")
        assert (status, body) == (200, persisted), (status, body)


def expect_request_pending(peer):
    assert peer.version() == "TLSv1.3" and peer.selected_alpn_protocol() == "http/1.1"
    previous = peer.gettimeout()
    peer.settimeout(0.075)
    try:
        byte = peer.recv(1)
    except TimeoutError:
        return
    finally:
        peer.settimeout(previous)
    raise AssertionError(("incomplete HTTPS request produced a response or closed", byte))


def check_concurrent_requests(context, port, persisted, peers):
    first = peers.enter_context(connect(port, context, strict_close=True))
    first.sendall(b"POST /counter HTTP/1.1\r\nHost: fixture.local\r\nContent-Length: 13\r\n\r\n"
                  b'{"value":')
    expect_request_pending(first)

    status, headers, body = exchange(context, port, "GET", "/counter")
    assert (status, headers.get_content_type(), body) == (200, "application/json", persisted)
    expect_request_pending(first)

    # Reuse the completed peer's slot. Both partial requests stay open for SIGTERM.
    second = peers.enter_context(connect(port, context, strict_close=True))
    second.sendall(b"GET /counter HTTP/1.1\r\nHost: fixture.local\r\n")
    expect_request_pending(second)
    return first, second


# Keep the entire pre-close and post-close observation inside the service's 10s deadline.
ABANDONED_SETUP_SECONDS = 3
ABANDONED_CANCEL_SECONDS = 3
SESSION_OBSERVE_SECONDS = 3


class DatabaseGate:
    def __init__(self, directory):
        self.directory = directory
        self.holder = None
        self.sample = 0

    def wait(self, predicate, deadline, description):
        last = None
        while time.monotonic() < deadline:
            try:
                sequence, snapshot = (self.directory / "locks").read_text().split(" ", 1)
            except FileNotFoundError:
                time.sleep(0.025)
                continue
            sequence = int(sequence)
            if sequence > self.sample:
                self.sample = sequence
                last = json.loads(snapshot)
                if self.holder is not None:
                    assert last["abandoned_holders"] == last["shutdown_holders"] == [self.holder], (
                        "independent advisory-lock holder lost a granted lock", self.holder, last,
                    )
                if predicate(last):
                    return last
            time.sleep(0.025)
        raise AssertionError(f"{description}. Last PostgreSQL observation was {last!r}")

    def hold(self):
        (self.directory / "begin").touch()
        snapshot = self.wait(
            lambda state: len(state["abandoned_holders"]) == 1
            and state["abandoned_holders"] == state["shutdown_holders"]
            and not state["abandoned_waiters"] and not state["shutdown_waiters"],
            time.monotonic() + 8, "independent PostgreSQL session did not hold both advisory locks",
        )
        self.holder = snapshot["abandoned_holders"][0]


def send_blocked_commit(peer, value):
    request = f'{{"value":{value}}}'.encode("ascii")
    peer.sendall(
        f"POST /counter HTTP/1.1\r\nHost: fixture.local\r\nContent-Length: {len(request)}\r\n\r\n".encode("ascii")
        + request
    )


def check_sibling_progress(context, port, persisted):
    status, headers, body = exchange(context, port, "GET", "/counter", wait_for_close=True)
    assert (status, headers.get_content_type(), body) == (200, "application/json", persisted)


def backend_identity(backend):
    return backend["pid"], backend["started"]


def backend_for(state, pid):
    return next((backend for backend in state["clients"] if backend["pid"] == pid), None)


def active_commit(state, pid):
    backend = backend_for(state, pid)
    return backend is not None and backend["state"] == "active" and backend["in_transaction"] and backend["commit"]


def idle_commits_since(previous, state):
    before = {backend_identity(backend): backend["query_started"] for backend in previous["clients"]}
    return [
        backend for backend in state["clients"]
        if backend["state"] == "idle" and not backend["in_transaction"] and backend["commit"]
        and backend["query_started"] is not None and backend["query_started"] != before.get(backend_identity(backend))
    ]


def successful_commit(context, port, gate, persisted, previous, description):
    status, headers, body = exchange(context, port, "POST", "/counter", (persisted,), wait_for_close=True)
    assert (status, headers.get_content_type(), body) == (200, "application/json", persisted)
    snapshot = gate.wait(
        lambda state: len(idle_commits_since(previous, state)) == 1,
        time.monotonic() + SESSION_OBSERVE_SECONDS,
        f"{description} did not retain an idle PostgreSQL backend after COMMIT",
    )
    assert snapshot["value"] == json.loads(persisted)["value"], (description, snapshot)
    return idle_commits_since(previous, snapshot)[0], snapshot


def repeated_commits(context, port, gate, persisted, before, description):
    first, after_first = successful_commit(context, port, gate, persisted, before, f"{description}: first successful POST")
    second, _ = successful_commit(
        context, port, gate, persisted, after_first, f"{description}: second successful POST",
    )
    assert backend_identity(first) == backend_identity(second), (
        f"{description}: consecutive successful requests opened different backends", first, second,
    )
    return second


@contextmanager
def occupy_sibling(context, port):
    with connect(port, context, strict_close=True) as peer:
        peer.sendall(b"GET /counter HTTP/1.1\r\nHost: fixture.local\r\n")
        expect_request_pending(peer)
        yield peer


def abandon_blocked_commit(context, port, gate, persisted):
    with ExitStack() as peers:
        # Hold the lower TLS slot while the higher slot runs two commits.
        lower = peers.enter_context(occupy_sibling(context, port))
        before = gate.wait(
            lambda state: True, time.monotonic() + SESSION_OBSERVE_SECONDS,
            "could not observe PostgreSQL activity before the first write",
        )
        retained = repeated_commits(context, port, gate, persisted, before, "HTTPS session reuse")
        expect_request_pending(lower)

        # Occupy the same higher slot, release the lower one, and route its
        # next request through the worker retained by the higher slot.
        higher = peers.enter_context(occupy_sibling(context, port))
        lower.close()
        before_switch = gate.wait(
            lambda state: backend_for(state, retained["pid"]) is not None,
            time.monotonic() + SESSION_OBSERVE_SECONDS, "retained PostgreSQL backend disappeared before slot switch",
        )
        switched, _ = successful_commit(context, port, gate, persisted, before_switch, "cross-slot HTTPS worker reuse")
        assert backend_identity(switched) == backend_identity(retained), (
            "moving between TLS slots changed the PostgreSQL worker", switched, retained,
        )
        expect_request_pending(higher)

        setup_deadline = time.monotonic() + ABANDONED_SETUP_SECONDS
        abandoned = peers.enter_context(connect(port, context, strict_close=True))
        send_blocked_commit(abandoned, 903)
        blocked = gate.wait(
            lambda state: len(state["abandoned_waiters"]) == 1 and not state["shutdown_waiters"]
            and active_commit(state, state["abandoned_waiters"][0]),
            setup_deadline, "abandoned COMMIT did not reach its advisory lock on an active backend",
        )
        waiter = blocked["abandoned_waiters"][0]
        assert backend_identity(backend_for(blocked, waiter)) == backend_identity(retained), (
            "blocked COMMIT used a different backend from the preceding successful requests", retained, blocked,
        )

        # The independent peer now needs another database worker while the
        # retained backend is still blocked in COMMIT.
        higher.close()
        check_sibling_progress(context, port, persisted)
        expect_request_pending(abandoned)
        gate.wait(
            lambda state: state["abandoned_waiters"] == [waiter] and active_commit(state, waiter),
            setup_deadline, "original COMMIT waiter disappeared before peer disconnect",
        )
        # Close the transport directly, without exchanging TLS close_notify.
        disconnected = time.monotonic()
        assert disconnected < setup_deadline, "disconnect no longer distinguishes cancellation from timeout"
        abandoned.close()
        cleared = gate.wait(
            lambda state: not state["abandoned_waiters"] and not state["shutdown_waiters"]
            and backend_for(state, waiter) is None,
            disconnected + ABANDONED_CANCEL_SECONDS,
            f"abandoned COMMIT backend {waiter} did not disappear within {ABANDONED_CANCEL_SECONDS}s "
            f"of peer disconnect while holder {gate.holder} remained granted",
        )
        assert cleared["value"] == json.loads(persisted)["value"], (
            "abandoned COMMIT changed the durable value", cleared,
        )

        first, after_first = successful_commit(context, port, gate, persisted, cleared, "HTTPS worker after cancellation")
        second, after_second = successful_commit(
            context, port, gate, persisted, after_first, "successive HTTPS worker after cancellation",
        )
        assert first["pid"] != waiter and second["pid"] != waiter and backend_for(after_second, waiter) is None, (
            "canceled backend admitted another request", waiter, first, second,
        )
        print(f"PostgreSQL PID {waiter} served both TLS slots and disappeared after cancellation. "
              f"Successors {first['pid']} and {second['pid']} completed without stale cancellation.")


def check_blocked_database(context, executable, database_port, password, certificates,
                           database_certificates, directory, persisted):
    gate = DatabaseGate(directory)
    try:
        gate.hold()
        gate.wait(
            lambda state: not state["clients"], time.monotonic() + SESSION_OBSERVE_SECONDS,
            "an earlier fixture service still owns a PostgreSQL backend",
        )
        with ExitStack() as peers:
            with Service(executable, database_port, password, certificates, database_certificates) as service:
                abandon_blocked_commit(context, service.port, gate, persisted)
                shutdown_peer = peers.enter_context(connect(service.port, context, strict_close=True))
                send_blocked_commit(shutdown_peer, 904)
                blocked = gate.wait(
                    lambda state: not state["abandoned_waiters"] and len(state["shutdown_waiters"]) == 1
                    and active_commit(state, state["shutdown_waiters"][0]),
                    time.monotonic() + 5, "fresh COMMIT did not reach its distinct SIGTERM advisory lock",
                )
                waiter = blocked["shutdown_waiters"][0]
                check_sibling_progress(context, service.port, persisted)
                expect_request_pending(shutdown_peer)
                gate.wait(
                    lambda state: state["shutdown_waiters"] == [waiter] and not state["abandoned_waiters"]
                    and active_commit(state, waiter),
                    time.monotonic() + 1, "fresh COMMIT waiter disappeared before SIGTERM",
                )
            assert shutdown_peer.recv(1) == b"", "the blocked database peer survived SIGTERM"
        expect_closed(service.port)
        gate.wait(
            lambda state: not state["clients"] and not state["shutdown_waiters"],
            time.monotonic() + SESSION_OBSERVE_SECONDS,
            "PostgreSQL backends survived SIGTERM",
        )
        expect_outcomes(service, [200] * 7)
    finally:
        (directory / "release").touch()


def run(executable, database_port, password, certificates, database_certificates, gate):
    trusted = tls_context(certificates, "trusted.pem")
    unrelated = tls_context(certificates, "wrong.pem")
    value = b'{"value":9223372036854775807}'
    with Service(executable, database_port, password, certificates, database_certificates) as service:
        port = service.port
        try:
            with connect(port, unrelated):
                raise AssertionError("an unrelated trust root accepted the server")
        except ssl.SSLCertVerificationError:
            pass
        status, headers, body = exchange(trusted, port, "GET", "/")
        assert status == 200 and headers.get_content_type() == "text/html", (status, headers, body)
        assert b"Counter: 0</p>" in body and headers["Connection"] == "close", body
        json_value = b'{"value":17}'
        status, headers, body = exchange(trusted, port, "POST", "/counter", (json_value[:7], json_value[7:]))
        assert status == 200 and headers.get_content_type() == "application/json" and body == json_value, (status, body)
        check_form(trusted, port, value)
        check_commit_faults(trusted, port, value)
        status, headers, body = exchange(trusted, port, "HEAD", "/counter")
        assert status == 200 and int(headers["Content-Length"]) == len(value) and body == b"", (status, headers, body)
        status, _, body = exchange(trusted, port, "POST", "/counter", (b'{"value":-1}',))
        assert status == 400 and body == b"invalid counter\n", (status, body)
        status, _, body = exchange(trusted, port, "POST", "/counter", length=129)
        assert status == 413 and body == b"invalid HTTP request\n", (status, body)
        status, _, body = exchange(trusted, port, "GET", "/missing")
        assert status == 404 and body == b"not found\n", (status, body)
        idle = connect(port, trusted)
    try:
        assert idle.recv(1) == b"", "active TLS session survived SIGTERM"
    except ConnectionResetError:
        # The peer may still be processing the client's final handshake record.
        pass
    finally:
        idle.close()
    expect_closed(port)
    expect_outcomes(service, [200, 200, 200, 400, 400, 400, 400, 413, 500, 200, 503, 200, 200, 400, 413, 404])

    with ExitStack() as peers:
        with Service(executable, database_port, password, certificates, database_certificates) as restarted:
            waiting = check_concurrent_requests(trusted, restarted.port, value, peers)
        for peer in waiting:
            assert peer.recv(1) == b"", "an authenticated partial request survived SIGTERM"
    expect_closed(restarted.port)
    expect_outcomes(restarted, [200])

    check_blocked_database(trusted, executable, database_port, password, certificates,
                           database_certificates, gate, value)

    rejected = [
        (b"truss-wrong-password", "fixture.local", "trusted.pem"),
        (password, "fixture.local", "wrong.pem"),
        (password, "wrong.local", "trusted.pem"),
    ]
    for secret, identity, anchors in rejected:
        with Service(executable, database_port, secret, certificates, database_certificates, identity, anchors) as service:
            status, _, body = exchange(trusted, service.port, "GET", "/counter")
            assert status == 500 and body == b"database failure\n", (status, body)
        expect_closed(service.port)
        expect_outcomes(service, [500])

    # A valid failed-write descriptor supplies no progress without SIGPIPE.
    with open(os.devnull, "rb") as read_only:
        with Service(executable, database_port, password, certificates, database_certificates,
                     error_output=read_only) as service:
            status, _, body = exchange(trusted, service.port, "GET", "/counter")
            assert status == 200 and body == value, (status, body)
        expect_closed(service.port)


if __name__ == "__main__":
    application, port, credential, directory, database_directory, gate_directory = sys.argv[1:]
    run(application, port, Path(credential).read_bytes(), Path(directory), Path(database_directory), Path(gate_directory))
    print(f"{Path(application).name} passed TLS 1.3, independent HTTPS progress with a stalled request, "
          "clean two-peer SIGTERM, shared PostgreSQL worker reuse across TLS slots and cancellation, "
          "database-worker shutdown, HTML templates, "
          "multipart rejection and limits, PostgreSQL restart, COMMIT faults, "
          "authenticated PostgreSQL trust rejection, exact bounded stderr outcomes, and a failed sink")
