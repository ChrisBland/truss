#!/usr/bin/env python3
"""Exercise the Truss TLS client against a controlled local trust root."""

import argparse
import contextlib
import hashlib
import os
from pathlib import Path
import shutil
import socket
import ssl
import subprocess
import tempfile
import threading
import time


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[2]
REQUEST = b"GET /health HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
RESPONSE = b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\nConnection: close\r\n\r\nab\x00\xff"


def certificates(directory):
    def openssl(*arguments):
        subprocess.run(["/usr/bin/openssl", *arguments], cwd=directory, check=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20)

    (directory / "root.cnf").write_text("""[req]
distinguished_name=dn
prompt=no
x509_extensions=ca
[dn]
CN=Truss TLS Loopback Root
[ca]
basicConstraints=critical,CA:TRUE
keyUsage=critical,keyCertSign,cRLSign
subjectKeyIdentifier=hash
""")
    openssl("req", "-x509", "-newkey", "rsa:2048", "-nodes", "-keyout", "root.key",
            "-out", "root.pem", "-days", "2", "-config", "root.cnf")
    contexts = {}
    for name, san in (("localhost", "DNS:localhost,IP:127.0.0.1,IP:::1"),
                      ("wrong.example", "DNS:wrong.example")):
        (directory / "leaf.ext").write_text(
            "basicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature,keyEncipherment\n"
            f"extendedKeyUsage=serverAuth\nsubjectAltName={san}\n"
        )
        openssl("req", "-new", "-newkey", "rsa:2048", "-nodes", "-out", f"{name}.csr",
                "-keyout", f"{name}.key", "-subj", f"/CN={name}")
        openssl("x509", "-req", "-in", f"{name}.csr", "-CA", "root.pem", "-CAkey", "root.key",
                "-CAcreateserial", "-out", f"{name}.pem", "-days", "2", "-extfile", "leaf.ext")
        tls = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        tls.minimum_version = ssl.TLSVersion.TLSv1_2
        tls.load_cert_chain(directory / f"{name}.pem", directory / f"{name}.key")
        contexts[name] = tls
    return contexts


def exchange(binary, tls, anchor, *, bind="127.0.0.1", peer="localhost", case="complete"):
    family = socket.AF_INET6 if ":" in bind else socket.AF_INET
    with socket.socket(family, socket.SOCK_STREAM) as listener:
        listener.bind((bind, 0))
        listener.listen(1)
        listener.settimeout(4)
        port = listener.getsockname()[1]
        received = bytearray()
        failures = []

        def serve():
            try:
                connection, _ = listener.accept()
                with connection:
                    connection.settimeout(4)
                    if case == "handshake-timeout":
                        assert connection.recv(8).startswith(b"\x16\x03")
                        while connection.recv(4096):
                            pass
                        return
                    try:
                        stream = tls.wrap_socket(connection, server_side=True)
                    except (ssl.SSLError, ConnectionResetError):
                        if case != "reject":
                            raise
                        return
                    with stream:
                        while len(received) < len(REQUEST):
                            data = stream.recv(len(REQUEST) - len(received))
                            if not data:
                                return
                            received.extend(data)
                        assert received == REQUEST, received
                        if case == "receive-timeout":
                            stream.sendall(RESPONSE[:17])
                            assert stream.recv(1) == b""
                            return
                        if case == "disconnect":
                            stream.sendall(RESPONSE[:-2])
                            with socket.socket(family, socket.SOCK_STREAM, fileno=stream.detach()) as raw:
                                raw.shutdown(socket.SHUT_RDWR)
                            return
                        for start, end in ((0, 3), (3, 23), (23, 55), (55, len(RESPONSE))):
                            stream.sendall(RESPONSE[start:end])
                            time.sleep(0.015)
                        with contextlib.suppress(ssl.SSLError, ConnectionResetError):
                            stream.unwrap().close()
            except Exception as error:
                failures.append(error)

        mode = {"handshake-timeout": "h", "receive-timeout": "r"}.get(case, "n")
        worker = threading.Thread(target=serve)
        worker.start()
        try:
            result = subprocess.run([binary, peer, str(port), anchor, mode],
                                    capture_output=True, timeout=6)
        finally:
            worker.join(timeout=5)
        assert not worker.is_alive(), case
        assert not failures, (case, failures, result)
        if case in ("reject", "handshake-timeout"):
            assert not received, (case, received)
        else:
            assert received == REQUEST, (case, received)
        return result


def live(binary, directory):
    contexts = certificates(directory)
    trusted = contexts["localhost"]
    root = str(directory / "root.pem")

    def expect(result, status, output):
        assert result.returncode == status and result.stdout == output, result

    expect(exchange(binary, trusted, root), 0, RESPONSE)
    expect(exchange(binary, trusted, root, peer="127.0.0.1"), 0, RESPONSE)
    expect(exchange(binary, trusted, root, bind="::1", peer="::1"), 0, RESPONSE)
    trusted.maximum_version = ssl.TLSVersion.TLSv1_2
    expect(exchange(binary, trusted, root), 0, RESPONSE)
    trusted.maximum_version = ssl.TLSVersion.MAXIMUM_SUPPORTED
    expect(exchange(binary, contexts["wrong.example"], root, case="reject"), 4, b"")
    expect(exchange(binary, trusted, "", case="reject"), 4, b"")
    expect(exchange(binary, trusted, root, case="handshake-timeout"), 5, b"")
    expect(exchange(binary, trusted, root, case="receive-timeout"), 6, RESPONSE[:17])
    expect(exchange(binary, trusted, root, case="disconnect"), 7, RESPONSE[:-2])
    invalid = subprocess.run([binary, "localhost@example", "443", root, "n"], capture_output=True, timeout=4)
    expect(invalid, 2, b"")
    print("Authenticated TLS loopback, identity, trust, deadline, and fragmentation checks passed")


def build_rustls_image(compiler, bootstrap, package, adapter, name, *, timeout=90):
    artifact = "libtruss-tls-engine.dylib"
    bundle = package.parent / f"{package.name}-{name}"
    with tempfile.TemporaryDirectory(prefix="truss-tls-prebuilt-") as temporary:
        prebuilt = Path(temporary)
        shutil.copyfile(adapter, prebuilt / artifact)
        package_hash = hashlib.sha256((package / "package.lock").read_bytes()).hexdigest()
        engine_hash = hashlib.sha256((prebuilt / artifact).read_bytes()).hexdigest()
        (prebuilt / "package.native.lock").write_text(
            "truss-native-tls-engine-lock-v1\ntarget aarch64-apple-darwin\nbackend rustls\n"
            f"package-lock {package_hash}\n{artifact} {engine_hash}\n"
        )
        subprocess.run([bootstrap, "stage-native", "--rustls", package, prebuilt, bundle],
                       check=True, timeout=timeout)
    compiler_option = ["--compiler", compiler] if compiler != bootstrap else []
    subprocess.run([bootstrap, "build-native", *compiler_option, package, bundle, name],
                   check=True, timeout=timeout)
    subprocess.run([bootstrap, "verify-native", "--bound", "--package", package, bundle, name],
                   check=True, timeout=timeout)
    return bundle / name


def build(compiler, bootstrap, adapter, package):
    package.mkdir()
    for name in ("main.truss", "package.truss", "package.lock"):
        shutil.copyfile(TESTS / name, package / name)
    subprocess.run(
        [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", package],
        check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=180,
    )
    lock = package / "package.lock"
    expected = lock.read_bytes()
    env = {**os.environ, "PATH": "/nonexistent"}
    subprocess.run([compiler, "lock", package], check=True, env=env, timeout=90)
    assert lock.read_bytes() == expected, "TLS fixture package pins changed"
    binary = build_rustls_image(compiler, bootstrap, package, adapter, "tls-loopback-test")
    subprocess.run([compiler, "check", package, "--replay-only"], check=True, env=env, timeout=90)
    return binary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--binary", type=Path)
    source.add_argument("--compiler", type=Path)
    parser.add_argument("--bootstrap", type=Path, help="stage dependencies and verify the managed native build")
    parser.add_argument("--adapter", type=Path, help="approved libtruss-tls-engine.dylib for --compiler")
    parser.add_argument("--no-live", action="store_true")
    args = parser.parse_args()
    if args.compiler and not args.adapter:
        parser.error("--compiler requires --adapter")
    with tempfile.TemporaryDirectory(prefix="truss-tls-loopback-") as temporary:
        directory = Path(temporary)
        if args.binary:
            binary = args.binary.resolve(strict=True)
        else:
            bootstrap = (args.bootstrap or args.compiler).resolve(strict=True)
            binary = build(args.compiler.resolve(strict=True), bootstrap, args.adapter.resolve(strict=True), directory / "app")
        if not args.no_live:
            live(binary, directory)
