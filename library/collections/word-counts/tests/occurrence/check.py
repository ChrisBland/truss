"""Audit caller portability and reject changes to released WordCounts bindings."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[3]
COUNTS = LIBRARY / "collections/word-counts"
VERSION = "1.0.0"
OFFLINE = {**os.environ, "PATH": "/nonexistent"}


def invoke(compiler, operation, package, *arguments):
    return subprocess.run(
        [compiler, operation, package, *arguments],
        env=OFFLINE, capture_output=True, text=True, timeout=120,
    )


def succeed(result):
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout


def prepare(package, provider, staged_store):
    package.mkdir()
    manifest = HERE / "hash" if provider == "hash" else HERE
    shutil.copyfile(manifest / "package.truss", package / "package.truss")
    shutil.copyfile(HERE / "fixture.truss", package / "main.truss")
    releases = {
        f"collections/word-counts/{VERSION}": COUNTS,
        f"collections/word-counts/{provider}/{VERSION}": COUNTS / provider,
        "memory/bytes/1.0.0": LIBRARY / "memory/bytes",
        "memory/bytes/inline/1.0.0": LIBRARY / "memory/bytes/inline",
        "collections/vec/1.0.0": LIBRARY / "collections/vec",
        "collections/vec/inline/1.0.0": LIBRARY / "collections/vec/inline",
    }
    for coordinate, source in releases.items():
        if staged_store is not None:
            source = staged_store / "truss" / coordinate
        shutil.copytree(source, package / "packages/truss" / coordinate)


def check_mutations(package, provider, proof_cache, receipts):
    module = package / "packages/truss" / f"{provider}-word-counts" / VERSION / f"{provider}_word_counts.truss"
    source = module.read_text()
    key_bounds = "if entry.length == key.len and entry.offset <= bytes.len and key.len <= bytes.len - entry.offset {"
    if provider == "linear":
        guard = "            " + key_bounds
        matched_key = "                if matched == key.len {\n                    proof { assert key_matches"
    else:
        guard = "                " + key_bounds + "\n                    let end = entry.offset + entry.length"
        matched_key = "                    if matched == key.len {\n                        proof { assert slice"
    store = "        rows[index] = CountEntry { offset: entry.offset, length: entry.length, count: entry.count + 1 }"
    overflow = """        if entry.count == COUNT_LIMIT {
            return Error(CountFailure { original: Counts { rows: rows_input, bytes: bytes, buckets: buckets }, reason: CountOverflow })
"""
    altered_overflow = """        if entry.count == COUNT_LIMIT {
            let mutable rows = rows_input
            rows[index] = CountEntry { offset: entry.offset, length: entry.length, count: 0 }
            return Error(CountFailure { original: Counts { rows: rows, bytes: bytes, buckets: buckets }, reason: CountOverflow })
"""
    edits = {
        "unchecked spelling": (matched_key, matched_key.replace("matched == key.len", "matched <= key.len")),
        "prefix matched as whole word": (guard, guard.replace("entry.length == key.len and ", "")),
        "count left unchanged": (store, store.replace("entry.count + 1", "entry.count")),
        "selected offset lost": (store, store.replace("offset: entry.offset", "offset: 0")),
        "neighbor overwritten": (store, "        if index > 0 { rows[0] = CountEntry { offset: 0, length: 0, count: 0 } }\n" + store),
        "overflow changes the count": (overflow, altered_overflow),
    }
    try:
        for description, (before, after) in edits.items():
            if source.count(before) != 1:
                raise AssertionError(description)
            module.write_text(source.replace(before, after))
            for compiler, receipt in receipts.items():
                proof_cache.write_bytes(receipt)
                succeed(invoke(compiler, "lock", package))
                if invoke(compiler, "check", package, "--replay-only").returncode == 0:
                    raise AssertionError(f"{description} replayed after the provider changed")
                rejected = invoke(compiler, "check", package, "--diagnostic-format=json")
                if rejected.returncode == 0 or json.loads(rejected.stderr)["code"] not in (
                    "proof.assertion", "proof.postcondition", "proof.unestablished",
                ):
                    raise AssertionError(f"{description}: {rejected.stdout}{rejected.stderr}")
            print(f"{provider} rejected {description}", flush=True)
    finally:
        module.write_text(source)


def suite(c0, c2, root, staged_store):
    compilers = (c0, c2)
    proof = root / "occurrence.caller"
    pin = None
    locks = []
    for provider in ("linear", "hash"):
        package = root / provider
        prepare(package, provider, staged_store)
        proof_cache = package / "build/aarch64-apple-darwin/.proof-cache"
        # Both stages write the same receipt path. Keep each verified baseline for the mutations.
        receipts = {}
        for compiler in compilers:
            for command in ("lock", "build"):
                succeed(invoke(compiler, command, package))
            succeed(invoke(compiler, "check", package, "--replay-only"))
            receipts[compiler] = proof_cache.read_bytes()
        locks.append((package / "package.lock").read_bytes())
        if pin is None:
            succeed(invoke(c0, "prove-caller", package, "-o", proof))
            pin = hashlib.sha256(proof.read_bytes()).hexdigest()
        receipt = succeed(invoke(c0, "check-caller", package, "--caller-evidence", proof, "--caller-pin", pin))
        if f"caller-sha256 {pin}" not in receipt.splitlines() or hashlib.sha256(proof.read_bytes()).hexdigest() != pin:
            raise AssertionError(receipt)
        check_mutations(package, provider, proof_cache, receipts)
        print(f"{provider} exact hit and increment replayed caller-sha256 {pin}", flush=True)
    if locks[0] == locks[1]:
        raise AssertionError("the same caller must replay with distinct provider locks")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--staged-store", type=Path, help="read selected releases from an installation")
    args = parser.parse_args()
    c0, c2 = args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True)
    staged_store = args.staged_store.resolve(strict=True) if args.staged_store else None
    with tempfile.TemporaryDirectory(prefix="truss-word-count-occurrence-") as directory:
        suite(c0, c2, Path(directory), staged_store)


if __name__ == "__main__":
    main()
