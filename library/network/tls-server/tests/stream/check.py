#!/usr/bin/env python3
"""Exercise native Truss TLS server transport on Darwin loopback."""

import argparse
from contextlib import contextmanager
from pathlib import Path
import runpy
import select
import socket
import ssl
import subprocess
import tempfile
import time


TESTS = Path(__file__).resolve().parent
CONTEXT = runpy.run_path(str(TESTS.parent / "check.py"))
PREMISES = (*CONTEXT["HOST_PREMISES"],
            "libSystem.malloc.tls-callback-state", "libSystem.free.tls-callback-state",
            "Security.SSLSetIOFuncs.fixed-socket-callbacks", "Security.SSLSetConnection.live-socket-state",
            "Security.SSLHandshake.nonblocking-socket", "Security.SSLRead.exclusive-byte-span",
            "Security.SSLWrite.shared-byte-span", "Security.SSLClose.nonblocking-socket",
            "libSystem.recv.exclusive-byte-span", "libSystem.send.shared-byte-span.no-sigpipe")


@contextmanager
def server(binary, keychain, der, mode, expected):
    with subprocess.Popen([binary, keychain, mode], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as child:
        try:
            child.stdin.write(der)
            child.stdin.close()
            ready, _, _ = select.select([child.stdout], [], [], 5)
            assert ready, (mode, "server did not announce a port")
            line = child.stdout.readline()
            assert line.strip().isdigit(), (mode, line)
            yield int(line)
            status = child.wait(timeout=6)
            rest = child.stdout.read()
            error = child.stderr.read()
            assert (status, rest, error) == (expected, b"", b""), (mode, status, rest, error)
        finally:
            if child.poll() is None:
                child.kill()
                child.wait(timeout=4)


def dial(port, receive_buffer=None):
    raw = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        raw.settimeout(4)
        if receive_buffer:
            raw.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, receive_buffer)
        raw.connect(("127.0.0.1", port))
        return raw
    except BaseException:
        raw.close()
        raise


def receive_exact(stream, count):
    output = bytearray()
    while len(output) < count:
        part = stream.recv(count - len(output))
        assert part, (count, len(output))
        output.extend(part)
    return bytes(output)


def live(binary, directory):
    with CONTEXT["identity_in_keychain"](binary, directory) as (keychain, der, _, root):
        trust = ssl.create_default_context(cafile=str(root))

        def connection(port, identity="localhost", buffer=None, context=trust):
            with dial(port, buffer) as raw:
                stream = context.wrap_socket(raw, server_hostname=identity)
            assert stream.version() == "TLSv1.2"
            return stream

        with server(binary, keychain, der, "n", 0) as port, connection(port) as stream:
            data = bytes(range(32))
            for start, end in ((0, 1), (1, 3), (3, 17), (17, 18), (18, len(data))):
                part = data[start:end]
                stream.sendall(part)
                assert receive_exact(stream, len(part)) == part

        with server(binary, keychain, der, "p", 0) as port, connection(port) as stream:
            assert receive_exact(stream, 32768) == b"p" * 32768

        with server(binary, keychain, der, "b", 0) as port, connection(port, buffer=65536) as stream:
            time.sleep(0.25)
            expected = (b"e" * 16384 + b"o" * 16384) * 128
            assert receive_exact(stream, len(expected)) == expected

        for identity, context in (("wrong.example", trust), ("localhost", ssl.create_default_context())):
            with server(binary, keychain, der, "n", 7) as port:
                try:
                    with connection(port, identity, context=context):
                        raise AssertionError("client accepted an untrusted server identity")
                except ssl.SSLCertVerificationError:
                    pass

        started = time.monotonic()
        with server(binary, keychain, der, "a", 4):
            pass
        assert time.monotonic() - started >= 0.25

        with server(binary, keychain, der, "h", 6) as port, dial(port) as raw:
            assert raw.recv(1) == b""

        with server(binary, keychain, der, "r", 9) as port, connection(port) as stream:
            assert stream.recv(1) == b""

        with server(binary, keychain, der, "s", 12) as port, connection(port, buffer=4096):
            # Keep the receive window saturated until the send deadline.
            time.sleep(0.6)

        with server(binary, keychain, der, "g", 8) as port, connection(port) as stream:
            stream.unwrap().close()

        with server(binary, keychain, der, "d", 11) as port, connection(port) as stream:
            with socket.socket(fileno=stream.detach()) as raw:
                raw.shutdown(socket.SHUT_RDWR)

    print("Authenticated TLS server exchange, partial transfers, failures, deadlines, and cleanup passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--binary", type=Path)
    source.add_argument("--compiler", type=Path)
    parser.add_argument("--verifier", type=Path)
    parser.add_argument("--bootstrap", type=Path, help="fetch dependencies when using a raw self-hosted compiler")
    parser.add_argument("--no-live", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="truss-tls-server-stream-") as temporary:
        directory = Path(temporary)
        verifier = args.verifier.resolve() if args.verifier else None
        binary = args.binary.resolve() if args.binary else CONTEXT["build"](
            args.compiler.resolve(), verifier, (args.bootstrap or verifier or args.compiler).resolve(),
            directory / "app", TESTS, "tls-server-stream-test", PREMISES)
        if not args.no_live:
            live(binary, directory)
