"""Mutate checkout UTF-8 sources to exercise proof and runtime rejection."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FIXTURE = Path(__file__).resolve().parent
CAPABILITY = FIXTURE.parent
PROVIDER = "encoding/streaming-utf8/inline"
VERSION = "1.0.0"
TRANSITION_MUTATIONS = (
    ("if byte == 244 { return WordTransition", "if byte <= 245 { return WordTransition"),
    ("remaining: 2, lower: 128, upper: 159", "remaining: 2, lower: 128, upper: 160"),
    ("remaining: cursor.remaining - 1", "remaining: cursor.remaining"),
    ("byte >= 9 and byte <= 13", "byte >= 9 and byte <= 14"),
)
CHUNK_MUTATIONS = (
    ("let next = accept(pending, input[at])",
     "let next = accept(pending, input[at])\n            accept(pending, input[at]);"),
    ("examined: at, malformed: true", "examined: at - 1, malformed: true"),
    ("let mutable pending = cursor",
     "if input.len == 1 { return Utf8ChunkStep { examined: 1, malformed: false, cursor: cursor } }\n"
     "        let mutable pending = cursor"),
)


def check(compiler, package, staged_store, case, fixture, mutations):
    package.mkdir()
    for source in fixture.glob("*.truss"):
        shutil.copyfile(source, package / source.name)
    lock = package / "package.lock"
    shutil.copyfile(fixture / "package.lock", lock)
    approved_lock = lock.read_bytes()
    packages = package / "packages" / "truss"
    for name, source in (
        ("encoding/streaming-utf8", CAPABILITY),
        (PROVIDER, CAPABILITY / "inline"),
    ):
        if staged_store:
            source = staged_store / "truss" / name / VERSION
        shutil.copytree(source, packages / name / VERSION)

    env = {**os.environ, "PATH": "/nonexistent"}

    def command(operation, *options, **kwargs):
        return subprocess.run([compiler, operation, package, *options],
                              env=env, timeout=90, **kwargs)

    command("lock", check=True)
    assert lock.read_bytes() == approved_lock, "package lock differs from the approved fixture"
    body = packages / PROVIDER / VERSION / "inline_streaming_utf8.truss"
    approved = body.read_text()
    for before, after in mutations:
        assert approved.count(before) == 1
        body.write_text(approved.replace(before, after))
        command("lock", check=True)
        rejected = command("check", capture_output=True, text=True)
        assert rejected.returncode != 0 and "budget" not in rejected.stderr, rejected
        assert "source verification failed" in rejected.stderr, rejected
    rejected_count = len(mutations)
    if case == "scalar-tail":
        finder = package / "find-lead.truss"
        approved = finder.read_text()
        actual = "return ScalarAt(prior)"
        assert approved.count(actual) == 1
        finder.write_text(approved.replace(actual, "return ScalarAt(floor)"))
        rejected = command("check", "--diagnostic-format=json", capture_output=True, text=True)
        assert rejected.returncode != 0 and any(
            f'"code":"{code}"' in rejected.stderr for code in ("proof.postcondition", "proof.unestablished")
        ), rejected
        rejected_count += 1
    if case == "chunks":
        before = "let next = accept(pending, input[at])"
        assert approved.count(before) == 1
        body.write_text(approved.replace(before, "let next = accept(pending, 65)"))
        command("lock", check=True)
        command("build", check=True)
        image = package / "build" / "aarch64-apple-darwin" / "streaming-utf8-chunks"
        rejected = subprocess.run([image], env=env, capture_output=True, timeout=10)
        assert rejected.returncode == 1, rejected
        rejected_count += 1
    print(f"{compiler.name} UTF-8 {case}: rejected {rejected_count} source mutations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compilers", nargs="+", type=Path)
    parser.add_argument("--staged-store", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="truss-utf8-contract-") as scratch:
        for index, compiler in enumerate(args.compilers):
            compiler = compiler.resolve(strict=True)
            for case, fixture, mutations in (
                ("transitions", FIXTURE, TRANSITION_MUTATIONS),
                ("chunks", FIXTURE / "chunks", CHUNK_MUTATIONS),
                ("scalar-tail", FIXTURE / "scalar-tail", ()),
            ):
                check(compiler, Path(scratch) / f"{index}-{case}", args.staged_store,
                      case, fixture, mutations)


if __name__ == "__main__":
    main()
