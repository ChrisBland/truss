"""Drive the BufferedBytes host adapter against a FIFO and TCP peer."""

import argparse
import os
import selectors
import socket
import subprocess
import tempfile
import threading
from pathlib import Path
from shutil import copy2


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[2]
PAYLOAD = b"a\r\nbcdefghi"


def receive_byte(process, expected):
    with selectors.DefaultSelector() as selector:
        selector.register(process.stdout, selectors.EVENT_READ)
        assert selector.select(4), f"missing {expected!r} from buffered I/O fixture"
        assert process.stdout.read(1) == expected


def check_pipe(binary, folder):
    path = folder / "input.fifo"
    os.mkfifo(path, 0o600)
    with subprocess.Popen([binary, path], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as process:
        try:
            process.stdin.write(b"p")
            process.stdin.flush()
            receive_byte(process, b"R")
            descriptor = os.open(path, os.O_WRONLY | os.O_NONBLOCK)
            try:
                process.stdin.write(b"Y")
                process.stdin.flush()
                receive_byte(process, b"W")
                assert os.write(descriptor, b"yz") == 2
                process.stdin.write(b"Y")
                process.stdin.flush()
                output, error = process.communicate(timeout=4)
                assert process.returncode == 0 and output == b"xyz", (process.returncode, output, error)
            finally:
                os.close(descriptor)
        finally:
            if process.poll() is None:
                process.kill()
                process.wait(timeout=4)


def check_tcp(binary):
    errors = []
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        listener.settimeout(4)

        def echo():
            try:
                stream, _ = listener.accept()
                with stream:
                    stream.settimeout(4)
                    received = bytearray()
                    while True:
                        fragment = stream.recv(16)
                        if not fragment:
                            break
                        received += fragment
                        assert len(received) <= len(PAYLOAD)
                    assert received == PAYLOAD, bytes(received)
                    for offset in range(0, len(PAYLOAD), 2):
                        stream.sendall(PAYLOAD[offset:offset + 2])
                    stream.shutdown(socket.SHUT_WR)
            except Exception as error:
                errors.append(error)

        peer = threading.Thread(target=echo)
        peer.start()
        try:
            result = subprocess.run([binary, str(listener.getsockname()[1])], input=b"t",
                                    capture_output=True, timeout=5)
        finally:
            peer.join(timeout=5)
        assert not peer.is_alive() and not errors, errors
        assert result.returncode == 0 and result.stdout == PAYLOAD, result


def test(binary):
    with tempfile.TemporaryDirectory(prefix="truss-buffered-io-data-") as temp:
        check_pipe(binary, Path(temp))
    check_tcp(binary)
    print("Buffered I/O FIFO retry and TCP payload, timeout, and cancellation checks passed")


def build_test(compiler, verifier, replay, bootstrap):
    with tempfile.TemporaryDirectory(prefix="truss-buffered-io-fixture-") as temp:
        root = Path(temp)
        for name in ("main.truss", "package.truss", "package.lock"):
            copy2(TESTS / name, root)
        subprocess.run(
            [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", root],
            check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=120,
        )
        expected = (root / "package.lock").read_bytes()
        subprocess.run([compiler, "lock", root], check=True)
        assert (root / "package.lock").read_bytes() == expected
        subprocess.run([compiler, "build", root], check=True)
        if replay:
            subprocess.run([compiler, "check", root, "--replay-only"], check=True)
        image = root / "build" / "aarch64-apple-darwin" / "buffered-io-tests"
        if verifier:
            subprocess.run([verifier, "verify", root, "--image", image, "--host"], check=True)
        test(image)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--binary", type=Path)
    modes.add_argument("--compiler", type=Path)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--verifier", type=Path)
    parser.add_argument("--bootstrap", type=Path, help="fetch dependencies when using a raw self-hosted compiler")
    args = parser.parse_args()
    if args.binary:
        test(args.binary.resolve())
    else:
        bootstrap = (args.bootstrap or args.verifier or args.compiler).resolve(strict=True)
        build_test(args.compiler.resolve(), args.verifier, args.replay, bootstrap)
