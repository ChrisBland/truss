"""Audit WordCounts caller evidence and diagnostic locations for mutated proofs."""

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


def prepare(package, provider, fixture, staged_store):
    package.mkdir()
    manifest = fixture / "hash" if provider == "hash" else fixture
    shutil.copyfile(manifest / "package.truss", package / "package.truss")
    shutil.copyfile(fixture / "fixture.truss", package / "main.truss")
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
    previous = """                Incremented(CountChange {
                    table: Counts { rows: rows, bytes: arena, buckets: buckets },
                    index: found.index, offset: found.offset, previous: found.count,
                })
"""
    append = "initialize_next(bytes, key[i])"
    overflow = """                if found.count == COUNT_LIMIT {
                    return Failed(CountFailure {
                        original: Counts { rows: input, bytes: arena, buckets: buckets }, reason: CountOverflow,
"""
    altered_overflow = """                if found.count == COUNT_LIMIT {
                    let mutable changed = input
                    changed[found.index] = CountEntry { offset: found.offset, length: key.len, count: 0 }
                    return Failed(CountFailure {
                        original: Counts { rows: changed, bytes: arena, buckets: buckets }, reason: CountOverflow,
"""
    edits = {
        "unsupported prior count": (previous, previous.replace("found.count", "0")),
        "wrong appended byte": (append, "initialize_next(bytes, UInt8(0))"),
        "overflow changes the row": (overflow, altered_overflow),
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
                    "proof.assertion", "proof.postcondition", "proof.unestablished", "proof.loop-invariant-back",
                ):
                    raise AssertionError(f"{description}: {rejected.stdout}{rejected.stderr}")
            print(f"{provider} rejected {description}", flush=True)
    finally:
        module.write_text(source)


def check_distinct_frames(compilers, root, staged_store):
    case = HERE / "distinct-frame"
    for provider in ("linear", "hash"):
        package = root / f"{provider}-distinct-frame"
        prepare(package, provider, case, staged_store)
        driver = (case / "common.truss").read_text() + "\n" + (case / "length-case.truss").read_text()
        (package / "main.truss").write_text(
            driver + "\nfunction main() -> UInt8 effects { host_io } { check_distinct_length(false) }\n",
        )
        source = package / "distinct-frame.truss"
        source.write_text((case / "window.truss").read_text() + "\n" + (case / source.name).read_text())
        succeed(invoke(compilers[0], "lock", package))

        original = source.read_text()
        correct_length = "assert rows[index].length == next_key.len"
        assert original.count(correct_length) == 1
        length_line = original.count("\n", 0, original.index(correct_length)) + 1
        try:
            source.write_text(original.replace(correct_length, correct_length + " + 1"))
            for compiler in compilers:
                rejected = invoke(compiler, "check", package, "--diagnostic-format=json")
                assert rejected.returncode != 0, (compiler, rejected.stdout)
                diagnostic = json.loads(rejected.stderr)
                assert diagnostic["code"] in ("proof.assertion", "proof.budget"), rejected.stderr
                if compiler == compilers[-1]:
                    primary = diagnostic.get("primary") or {}
                    assert primary.get("file") == source.name and primary.get("line") == length_line, rejected.stderr
        finally:
            source.write_text(original)

        tail = "            Success(W.Counts { rows: rows, bytes: bytes, buckets: buckets })"
        assert original.count(tail) == 1
        assert original.count("            let rows = updated.rows") == 1
        invalid = original.replace("            let rows = updated.rows", "            let mutable rows = updated.rows")
        frame = "assert same_elements_range(rows, old(initial_rows), 0, old(initial_rows.len))"
        invalid = invalid.replace(tail, f"""            pop_initialized(rows);
            pop_initialized(rows);
            proof {{
                assert rows.len == 0
                {frame}
            }}
{tail}""")
        stale_line = invalid.count("\n", 0, invalid.rindex(frame)) + 1
        try:
            source.write_text(invalid)
            for compiler in compilers:
                rejected = invoke(compiler, "check", package, "--diagnostic-format=json")
                assert rejected.returncode != 0, (compiler, rejected.stdout)
                diagnostic = json.loads(rejected.stderr)
                assert diagnostic["code"] in (
                    "proof.assertion", "proof.postcondition", "proof.unestablished", "proof.budget",
                ), (compiler, rejected.stderr)
                if compiler == compilers[-1]:
                    primary = diagnostic.get("primary") or {}
                    assert primary.get("file") == source.name and primary.get("line") == stale_line, rejected.stderr
        finally:
            source.write_text(original)

        print(f"{provider} rejected a wrong appended length and a stale row frame", flush=True)


def check_distinct_byte(compilers, root, staged_store):
    case = HERE / "distinct-frame"
    checked_frame = (case / "window.truss").read_text() + "\n" + (case / "distinct-byte.truss").read_text()
    premise = "    requires previous[different] != next_key[different]"
    contradiction = "                assert false"
    assert checked_frame.count(contradiction) == 1 and checked_frame.count(premise) == 1
    contradiction_line = checked_frame.count("\n", 0, checked_frame.index(contradiction)) + 1
    driver = (case / "common.truss").read_text() + "\n" + (case / "byte-case.truss").read_text()
    driver = driver.replace("function check_distinct_byte()", "function main()")

    for provider in ("linear", "hash"):
        package = root / f"{provider}-distinct-byte"
        prepare(package, provider, case, staged_store)
        (package / "main.truss").write_text(driver)
        frame = package / "distinct-byte.truss"
        frame.write_text(checked_frame)
        succeed(invoke(compilers[0], "lock", package))
        try:
            frame.write_text(checked_frame.replace(premise, "    requires true"))
            for compiler in compilers:
                rejected = invoke(compiler, "check", package, "--diagnostic-format=json")
                assert rejected.returncode != 0, rejected
                diagnostic = json.loads(rejected.stderr)
                assert diagnostic["code"] in ("proof.assertion", "proof.unestablished", "proof.budget"), rejected.stderr
                if diagnostic["code"] == "proof.budget":
                    primary = diagnostic.get("primary") or {}
                    assert primary.get("file") == frame.name and primary.get("line") == contradiction_line, rejected.stderr
        finally:
            frame.write_text(checked_frame)
        print(f"{provider} rejected the distinct-byte proof with its mismatch premise removed", flush=True)


def retained_row_fixture(byte_witness):
    case = HERE / "retained-row"
    proof = "byte-row.truss" if byte_witness else "retained-row.truss"
    driver = "byte-case.truss" if byte_witness else "length-case.truss"
    entry = "check_retained_byte_case" if byte_witness else "check_retained_length_case"
    premise = "    requires spelling[different] != key[different]" if byte_witness \
        else "    requires spelling.len != key.len"
    source = (case / "window.truss").read_text() + "\n" + (case / proof).read_text()
    program = (case / "seed.truss").read_text() + "\n" + (case / driver).read_text()
    return source, program.replace(f"function {entry}()", "function main()"), premise


def check_retained_rows(compilers, root, staged_store, *, byte_witness=False):
    fixture = "retained-byte-row" if byte_witness else "retained-row"
    case = HERE / "retained-row"
    checked, driver, premise = retained_row_fixture(byte_witness)
    for provider in ("linear", "hash"):
        package = root / f"{provider}-{fixture}"
        prepare(package, provider, case, staged_store)
        (package / "main.truss").write_text(driver)
        source = package / "retained-row.truss"
        source.write_text(checked)
        succeed(invoke(compilers[0], "lock", package))

        claim = "                    assert false"
        assert checked.count(premise) == 1 and checked.count(claim) == 1
        try:
            source.write_text(checked.replace(premise, "    requires true"))
            for compiler in compilers:
                rejected = invoke(compiler, "check", package, "--diagnostic-format=json")
                assert rejected.returncode != 0, rejected
                diagnostic = json.loads(rejected.stderr)
                assert diagnostic["code"] in ("proof.assertion", "proof.budget"), rejected.stderr
                primary = diagnostic.get("primary") or {}
                if primary:
                    line = checked.count("\n", 0, checked.index(claim)) + 1
                    assert primary.get("file") == source.name and primary.get("line") == line, rejected.stderr
        finally:
            source.write_text(checked)
        print(f"{provider} rejected the {fixture} proof with its distinctness premise removed", flush=True)


def suite(c0, c2, root, staged_store):
    compilers = (c0, c2)
    proof = root / "observe.caller"
    pin = None
    locks = []
    for provider in ("linear", "hash"):
        package = root / provider
        prepare(package, provider, HERE, staged_store)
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
        print(f"{provider} exact observation replayed caller-sha256 {pin}", flush=True)
    if locks[0] == locks[1]:
        raise AssertionError("the same caller must replay with distinct provider locks")
    check_distinct_frames(compilers, root, staged_store)
    check_distinct_byte(compilers, root, staged_store)
    check_retained_rows(compilers, root, staged_store)
    check_retained_rows(compilers, root, staged_store, byte_witness=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--staged-store", type=Path, help="read selected releases from an installation")
    args = parser.parse_args()
    c0, c2 = args.bootstrap.resolve(strict=True), args.self_hosted.resolve(strict=True)
    staged_store = args.staged_store.resolve(strict=True) if args.staged_store else None
    with tempfile.TemporaryDirectory(prefix="truss-word-count-observe-") as directory:
        suite(c0, c2, Path(directory), staged_store)


if __name__ == "__main__":
    main()
