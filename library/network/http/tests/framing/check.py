#!/usr/bin/env python3
"""Compare the published HTTP scanner with a byte-suffix reference."""

import argparse
import os
from pathlib import Path
from runpy import run_path
import shutil
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
fetch_packages = run_path(str(TESTS.parent / "resume/check.py"))["fetch_packages"]
TOOL_ENV = {**os.environ, "PATH": "/nonexistent"}
IMAGE = Path("build/aarch64-apple-darwin/http-framing-test")
TRANSITIONS = 2 * 256 * 256


def delimiter_transitions():
    output = bytearray()
    for delimiter in (b"\r\n", b"\r\n\r\n"):
        for prefix in range(256):
            pending = delimiter[:prefix] if prefix < len(delimiter) else b""
            for byte in range(256):
                data = pending + bytes([byte])
                matched = max(size for size in range(len(delimiter) + 1)
                              if data.endswith(delimiter[:size]))
                output.append(4 if matched == len(delimiter) else matched)
    return bytes(output)


def run(compiler, action, package, *options, check=True):
    return subprocess.run([compiler, action, package, *options],
                          check=check, capture_output=True, env=TOOL_ENV, timeout=90)


def reject(compiler, package, source, original, replacement):
    text = source.read_text()
    assert text.count(original) == 1, source
    try:
        source.write_text(text.replace(original, replacement))
        run(compiler, "lock", package)
        result = run(compiler, "build", package, check=False)
        message = result.stderr.lower()
        assert result.returncode != 0 and b"budget" not in message, result.stderr
        assert b"proof" in message or b"source verification" in message or b"postcondition" in message, result.stderr
    finally:
        source.write_text(text)


def check(compiler, c0, package, expected):
    package.mkdir()
    for filename in ("main.truss", "package.truss", "package.lock"):
        shutil.copyfile(TESTS / filename, package / filename)
    fetch_packages(c0, package)
    lock = package / "package.lock"
    retained = lock.read_bytes()
    run(compiler, "lock", package)
    assert lock.read_bytes() == retained, "HTTP framing package pins changed"
    run(compiler, "build", package)
    run(compiler, "check", package, "--replay-only")
    binary = package / IMAGE
    result = subprocess.run([binary, "emit-projections"], check=True, capture_output=True, timeout=12)
    assert len(result.stdout) == TRANSITIONS and not result.stderr
    if result.stdout != expected:
        index = next(i for i, (actual, want) in enumerate(zip(result.stdout, expected)) if actual != want)
        window, byte = divmod(index, 256)
        delimiter, prefix = divmod(window, 256)
        raise AssertionError((compiler, (2, 4)[delimiter], prefix, byte, result.stdout[index], expected[index]))
    if compiler != c0:
        report = run(c0, "verify", package, "--image", binary, "--function", "delimiter_progress").stdout
        assert b"verified linked ARM64 body of delimiter_progress" in report, report

    projection = package / "packages/truss/network/http/http-one/1.0.0/http_one.truss"
    reject(compiler, package, projection,
           "if byte == '\\r' { return if matched == 2 { 3 } else { 1 } }",
           "if byte == '\\r' { return if matched == 2 { 2 } else { 1 } }")
    reject(compiler, package, package / "main.truss",
           "H.take_payload(available - split, first.remaining)",
           "H.take_payload(available - split, declared)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    args = parser.parse_args()
    expected = delimiter_transitions()
    bootstrap = args.bootstrap.resolve(strict=True)
    self_hosted = args.self_hosted.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="truss-http-framing-") as temporary:
        for index, compiler in enumerate((bootstrap, self_hosted)):
            check(compiler, bootstrap, Path(temporary) / str(index), expected)
    print("HTTP framing source proofs, rejected mutations, and 131072 native delimiter observations per compiler passed.")
