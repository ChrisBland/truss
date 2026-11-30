#!/usr/bin/env python3
"""Check the public contiguous HTTP head boundary and reject an offset shift."""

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
IMAGE = Path("build/aarch64-apple-darwin/http-head-arrival")


def run(compiler, action, package, *options, check=True):
    return subprocess.run([compiler, action, package, *options],
                          check=check, capture_output=True, env=TOOL_ENV, timeout=90)


def shifted_offset(compiler, package):
    implementation = package / "packages/truss/network/http/http-one/1.0.0/http_one.truss"
    contract = package / "packages/truss/network/http/1.0.0/http.truss"
    caller = package / "main.truss"
    lock = package / "package.lock"
    saved = {path: path.read_bytes() for path in (implementation, contract, caller, lock)}
    exact = "        scan_initial_match(input, &delimiter[0..4])\n"
    shifted = ("        let end = scan_initial_match(input, &delimiter[0..4])\n"
               "        if end != 0 and end < input.len { return end + 1 }\n"
               "        end\n")
    source = implementation.read_text()
    assert source.count(exact) == 1
    try:
        implementation.write_text(source.replace(exact, shifted))
        run(compiler, "lock", package)
        rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
        assert rejected.returncode != 0 and b"budget" not in rejected.stderr, rejected.stderr
        assert any(code in rejected.stderr for code in (b"proof.postcondition", b"proof.unestablished")), rejected.stderr

        source = contract.read_text()
        bound = source.index("        ensures if result == 0", source.index("    function framing_head_end("))
        end = source.index("        terminates", bound)
        contract.write_text(source[:bound] + "        ensures result <= input.len and (result == 0 or result >= 4)\n"
                            + source[end:])
        source = caller.read_text()
        checked = "    if end != 0 {\n"
        assert source.count(checked) == 1
        start = source.index(checked)
        end = source.index("\n    end\n", start)
        caller.write_text(source[:start] + source[end + 1:])
        run(compiler, "lock", package)
        run(compiler, "check", package)
    finally:
        for path, content in saved.items():
            path.write_bytes(content)


def check(compilers):
    with tempfile.TemporaryDirectory(prefix="truss-http-head-arrival-") as temporary:
        package = Path(temporary)
        for name in ("main.truss", "package.truss", "package.lock"):
            shutil.copyfile(TESTS / name, package / name)
        fetch_packages(compilers[0], package)
        lock = package / "package.lock"
        approved = lock.read_bytes()
        for compiler in compilers:
            run(compiler, "lock", package)
            assert lock.read_bytes() == approved
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)
            shifted_offset(compiler, package)
    print("HTTP head arrival passed native parity, strict replay, and exact-only offset rejection in both stages")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    args = parser.parse_args()
    compilers = [tool.resolve(strict=True) for tool in (args.bootstrap, args.self_hosted)]
    check(compilers)
