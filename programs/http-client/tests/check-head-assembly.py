#!/usr/bin/env python3
"""Check exact head assembly through the HTTP client's append operation."""

import argparse
import os
from pathlib import Path
from runpy import run_path
import shutil
import subprocess
import tempfile


PROGRAM = Path(__file__).resolve().parents[1]
LIBRARY = PROGRAM.parents[1] / "library"
fetch_packages = run_path(str(LIBRARY / "network/http/tests/resume/check.py"))["fetch_packages"]
build_rustls_image = run_path(str(LIBRARY / "network/tls/tests/check.py"))["build_rustls_image"]
with_tls_preflight = run_path(str(PROGRAM / "tests" / "check.py"))["with_tls_preflight"]
OFFLINE = {**os.environ, "PATH": "/nonexistent"}
COMPILER_TIMEOUT = 900


def run(compiler, package, action, *options, check=True):
    result = subprocess.run([compiler, action, package, *options], capture_output=True,
                            env=OFFLINE, timeout=COMPILER_TIMEOUT)
    if check:
        assert result.returncode == 0, result
    return result


def replace_once(source, original, changed):
    assert source.count(original) == 1, original
    return source.replace(original, changed)


def reject_wrong_origin(compiler, package, entry, source):
    wrong = replace_once(source, "&input[at..end], carry)", "&input[0..end - at], carry)")
    entry.write_text(wrong)
    rejected = run(compiler, package, "check", "--diagnostic-format=json", check=False)
    assert rejected.returncode != 0 and b"proof.assertion" in rejected.stderr, rejected.stderr

    bounds_only = wrong.replace("        invariant same_bytes(storage, 0, input, 0, at)\n", "").replace(
        "    ensures result <= input.len and same_bytes(storage, 0, input, 0, result)\n",
        "    ensures result <= input.len\n")
    start = bounds_only.index("        proof { assert same_bytes(storage, 0, input, 0, at) }")
    end = bounds_only.index("        at = at + step.count\n", start)
    entry.write_text(bounds_only[:start] + bounds_only[end:])
    run(compiler, package, "check")



def check_two_messages(compiler, package, entry, build):
    source = (PROGRAM / "tests" / "two-messages" / "main.truss").read_text()
    entry.write_text(with_tls_preflight(source))
    image = build("two-messages")
    native = subprocess.run([image], check=True, capture_output=True, timeout=10)
    assert native.stdout == b"ABCDxy" * 111 and not native.stderr, native

    drain = "    if drain_partitions(input, window, body, line, ends) == false {"
    stale = replace_once(source, drain, "    let before = window.first\n" + drain)
    stale = replace_once(stale, "    let copied = append_partitions(head, input, start, ends)",
                         "    let available = window.last - start\n"
                         "    let copied = append_partitions(head, &input[0..before + available], before, ends)")
    entry.write_text(stale)
    rejected = run(compiler, package, "check", "--diagnostic-format=json", check=False)
    assert rejected.returncode != 0 and any(code in rejected.stderr for code in (
        b"proof.postcondition", b"proof.unestablished",
    )), rejected.stderr

    copy_clause = "                and same_bytes(head, 0, input, result.start, result.copied)\n"
    entry.write_text(replace_once(stale, copy_clause, ""))
    run(compiler, package, "check")

    boundary = "    if window.first != body_start + declared {"
    oversized = replace_once(source, boundary, "    if window.first < body_start + declared {")
    entry.write_text(oversized)
    rejected = run(compiler, package, "check", "--diagnostic-format=json", check=False)
    assert rejected.returncode != 0 and any(code in rejected.stderr for code in (
        b"proof.postcondition", b"proof.unestablished",
    )), rejected.stderr
    admitted = "            result.start == old(window.first) + declared"
    entry.write_text(replace_once(oversized, admitted, "            old(window.first) <= result.start"))
    run(compiler, package, "check")


def check(bootstrap, self_hosted, adapter):
    with tempfile.TemporaryDirectory(prefix="truss-http-head-assembly-") as directory:
        package = Path(directory) / "app"
        package.mkdir()
        for source in PROGRAM.glob("*.truss"):
            shutil.copyfile(source, package / source.name)
        lock = package / "package.lock"
        shutil.copyfile(PROGRAM / "package.lock", lock)
        approved_lock = lock.read_bytes()
        entry = package / "main.truss"
        source = (PROGRAM / "tests" / "head-assembly" / "main.truss").read_text()
        fetch_packages(bootstrap, package)
        for stage, compiler in (("c0", bootstrap), ("c2", self_hosted)):
            def build(name):
                return build_rustls_image(compiler, bootstrap, package, adapter, f"{name}-{stage}", timeout=COMPILER_TIMEOUT)

            entry.write_text(with_tls_preflight(source))
            run(compiler, package, "lock")
            assert lock.read_bytes() == approved_lock
            image = build("head-assembly")
            subprocess.run([image], check=True, timeout=10)
            reject_wrong_origin(compiler, package, entry, source)
            check_two_messages(compiler, package, entry, build)
    print("HTTP head assembly preserved exact copied and unread bytes across adjacent offers")
    print("Two HTTP responses retained exact handoff bytes and acknowledged body output across 111 schedules")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--adapter", type=Path, required=True, help="approved libtruss-tls-engine.dylib")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True), args.adapter.resolve(strict=True))
