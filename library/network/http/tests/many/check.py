#!/usr/bin/env python3
"""Check the published head scanner over any finite sequence of adjacent offers."""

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
IMAGE = Path("build/aarch64-apple-darwin/http-head-many-offers")


def reject_resets(compiler, package):
    main = package / "main.truss"
    approved = main.read_text()
    try:
        main.write_text(replace_once(approved, "        split = step.split", "        split = 0"))
        rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
        assert rejected.returncode != 0 and b"proof.loop-invariant-back" in rejected.stderr, rejected.stderr

        main.write_text(replace_once(approved, "        carry = step.state", "        carry = 0"))
        run(compiler, "build", package)
        run(compiler, "check", package, "--replay-only")
        native = subprocess.run([package / IMAGE], capture_output=True, timeout=10)
        assert native.returncode == 1 and not native.stdout and not native.stderr, native
    finally:
        main.write_text(approved)


def check(bootstrap, self_hosted, output_directory=None):
    workspace = (nullcontext(output_directory) if output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-http-head-many-"))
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
            reject_resets(compiler, package)
        if output_directory:
            shutil.rmtree(package / "build")
    print("HTTP many-offer proofs, native scans, strict replay, and carry mutations passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package in a new directory")
    args = parser.parse_args()
    check(args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True),
          args.output_directory)
