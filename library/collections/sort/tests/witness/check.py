"""Audit portable caller identity and mutated lexicographic order proofs."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FIXTURE = Path(__file__).resolve().parent
TRANSITIVE = FIXTURE.parent / "lexicographic"
LIBRARY = FIXTURE.parents[3]
RELEASES = {
    ("sort", "1.0.0"): LIBRARY / "collections/sort",
    ("inline-sort", "1.0.0"): LIBRARY / "collections/sort/inline",
    ("bytes", "1.0.0"): LIBRARY / "memory/bytes",
    ("inline-bytes", "1.0.0"): LIBRARY / "memory/bytes/inline",
}
ENV = {**os.environ, "PATH": "/nonexistent"}
PROVIDER = "packages/truss/collections/sort/inline/1.0.0/inline_sort.truss"
COMPARISON = "bytes[left.offset + different] < bytes[right.offset + different]"


def run(compiler, operation, package, *options, check=True):
    return subprocess.run([compiler, operation, package, *options],
                          env=ENV, check=check, capture_output=True, text=True, timeout=90)


def prepare(package, installed_store, fixture=FIXTURE):
    package.mkdir()
    for source in sorted(fixture.glob("*.truss")):
        shutil.copyfile(source, package / source.name)
    for (name, version), source in RELEASES.items():
        if installed_store:
            source = installed_store / "truss" / name / version
        shutil.copytree(source, package / "packages" / "truss" / name / version)


def change(package, relative, original, replacement):
    file = package / relative
    source = file.read_text()
    assert source.count(original) == 1, (file, original)
    file.write_text(source.replace(original, replacement))


def native(compiler, package):
    run(compiler, "lock", package)
    run(compiler, "build", package)
    run(compiler, "check", package, "--replay-only")
    executable = package / "build" / "aarch64-apple-darwin" / "witnessed-byte-sort"
    subprocess.run([executable], env=ENV, check=True, timeout=15)


def rejection(compiler, package, installed_store, mutation, codes, goal=None, *, fixture=FIXTURE):
    prepare(package, installed_store, fixture)
    change(package, *mutation)
    run(compiler, "lock", package)
    rejected = run(compiler, "check", package, "--diagnostic-format=json", check=False)
    assert rejected.returncode, rejected
    diagnostic = json.loads(rejected.stderr)
    assert diagnostic["code"] in codes, rejected
    if goal:
        assert goal in diagnostic["goal"], rejected


def verify(bootstrap, self_hosted, root, installed_store):
    original = root / "original"
    prepare(original, installed_store)
    run(bootstrap, "lock", original)

    caller = root / "witness.caller"
    run(bootstrap, "prove-caller", original, "-o", caller)
    pin = hashlib.sha256(caller.read_bytes()).hexdigest()
    alternate = root / "alternate"
    prepare(alternate, installed_store)
    change(alternate, PROVIDER, f"        ByteKeyComparison {{\n            before: {COMPARISON},",
           f"        let before = {COMPARISON}\n        ByteKeyComparison {{\n            before: before,")
    native(self_hosted, alternate)
    checked = run(bootstrap, "check-caller", alternate, "--caller-evidence", caller, "--caller-pin", pin)
    assert f"caller-sha256 {pin}" in checked.stdout, checked

    for index, compiler in enumerate((bootstrap, self_hosted)):
        rejection(compiler, root / f"missing-prefix-{index}", installed_store,
                  ("comparison.truss", "    if matched != different { return false }\n", ""),
                  {"proof.call-precondition"}, "same_bytes")
        rejection(compiler, root / f"equal-witness-{index}", installed_store,
                  ("comparison.truss",
                   "    if bytes[left.offset + different] == bytes[right.offset + different] { return false }\n",
                   ""),
                  {"proof.call-precondition"}, "!=")
        rejection(compiler, root / f"reverse-order-{index}", installed_store,
                  (PROVIDER, f"before: {COMPARISON},", f"before: {COMPARISON.replace('<', '>')},"),
                  {"proof.postcondition", "proof.unestablished"})
    print(f"verified witnessed byte comparison with caller-sha256 {pin}")


def verify_transitive(bootstrap, self_hosted, root, installed_store):
    stages = (bootstrap, self_hosted)
    paths = tuple(root / f"lexicographic-{index}" for index in range(len(stages)))
    for compiler, package in zip(stages, paths):
        prepare(package, installed_store, TRANSITIVE)
        run(compiler, "lock", package)

    caller = root / "lexicographic.caller"
    run(bootstrap, "prove-caller", paths[0], "-o", caller)
    pin = hashlib.sha256(caller.read_bytes()).hexdigest()
    replayed = run(bootstrap, "check-caller", paths[1], "--caller-evidence", caller, "--caller-pin", pin)
    assert f"caller-sha256 {pin}" in replayed.stdout, replayed

    controls = (
        ("main.truss", "        return first\n    }\n    if first == second",
         "        return second\n    }\n    if first == second"),
        ("prefix-chains.truss", "        return length", "        return length + 1"),
        ("prefix-chains.truss", "and (left.length < right.length or left.index < right.index)",
         "and (left.length < right.length or left.index > right.index)"),
        ("main.truss", "requires arena[left.offset + first] < arena[center.offset + first]",
         "requires arena[left.offset + first] <= arena[center.offset + first]"),
    )
    codes = {"proof.assertion", "proof.postcondition", "proof.unestablished"}
    for stage, compiler in enumerate(stages):
        for index, mutation in enumerate(controls):
            rejection(compiler, root / f"lexicographic-control-{stage}-{index}", installed_store,
                      mutation, codes, fixture=TRANSITIVE)
    print(f"verified transitive lexicographic witnesses with caller-sha256 {pin}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--staged-store", type=Path)
    args = parser.parse_args()
    bootstrap = args.bootstrap.resolve(strict=True)
    self_hosted = args.self_hosted.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="truss-sort-witness-") as scratch:
        verify(bootstrap, self_hosted, Path(scratch), args.staged_store)
        verify_transitive(bootstrap, self_hosted, Path(scratch), args.staged_store)


if __name__ == "__main__":
    main()
