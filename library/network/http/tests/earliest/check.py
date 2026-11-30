#!/usr/bin/env python3
"""Check the first delimiter boundary using the published scanner."""

import argparse
from contextlib import nullcontext
from pathlib import Path
from runpy import run_path
import shutil
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[3]
RESUME = run_path(str(TESTS.parent / "resume" / "check.py"))
run = RESUME["run"]
fetch_packages = RESUME["fetch_packages"]
replace_once = RESUME["replace_once"]
IMAGE = Path("build/aarch64-apple-darwin/http-head-earliest")


def reject_proof(compiler, package):
    main = package / "main.truss"
    approved = main.read_text()
    replacements = (
        ("if matched == 2 { return finish_pair(input, at, matched) }", "if matched == 2 { return 4 }",
         "ensures if matched == 2 { result == 2 } else { result == 4 }", "ensures result == 2 or result == 4"),
        ("candidate + finish_candidate(input, candidate, first.matched)", "input.len",
         "ensures result > 0 and result <= candidate + 4", "ensures result > 0 and result <= input.len"),
    )
    try:
        for before, after, precise, weaker in replacements:
            mutation = replace_once(approved, before, after)
            main.write_text(mutation)
            rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
            assert rejected.returncode != 0 and b"budget" not in rejected.stderr, rejected.stderr
            assert any(code in rejected.stderr for code in (b"proof.postcondition", b"proof.unestablished")), rejected.stderr
            main.write_text(replace_once(mutation, precise, weaker))
            run(compiler, "check", package)
    finally:
        main.write_text(approved)


def reject_wrong_boundary(compiler, package):
    main = package / "main.truss"
    approved = main.read_text()
    try:
        main.write_text(replace_once(approved, "if first.complete { return first.consumed }",
                                        "if first.complete { return candidate + 4 }"))
        run(compiler, "build", package)
        run(compiler, "check", package, "--replay-only")
        native = subprocess.run([package / IMAGE], capture_output=True, timeout=10)
        assert native.returncode == 3 and not native.stdout and not native.stderr, native
    finally:
        main.write_text(approved)


def check(bootstrap, self_hosted, output_directory=None):
    workspace = (nullcontext(output_directory) if output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-http-head-earliest-"))
    with workspace as directory:
        package = Path(directory)
        if output_directory:
            package.mkdir()
        for name in ("main.truss", "package.truss", "package.lock"):
            shutil.copyfile(TESTS / name, package / name)
        fetch_packages(bootstrap, package)
        lock = package / "package.lock"
        approved = lock.read_bytes()
        for compiler in (bootstrap, self_hosted):
            run(compiler, "lock", package)
            assert lock.read_bytes() == approved
            run(compiler, "build", package)
            run(compiler, "check", package, "--replay-only")
            subprocess.run([package / IMAGE], check=True, timeout=10)
            reject_proof(compiler, package)
            reject_wrong_boundary(compiler, package)
        if output_directory:
            shutil.rmtree(package / "build")
    print("HTTP earliest delimiter proofs, native scans, strict replay, and mutations passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package in a new directory")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True),
          args.output_directory)
