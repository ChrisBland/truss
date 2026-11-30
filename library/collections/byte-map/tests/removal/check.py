"""Verify owning byte-key deletion, arena compaction, and workspace rollback."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[3]
OFFLINE = {**os.environ, "PATH": "/nonexistent"}
TARGET = "aarch64-apple-darwin"
PROVIDER = "packages/truss/collections/byte-map/linear/1.0.0/linear_byte_map.truss"
RELEASES = {
    "collections/byte-map/1.0.0": "collections/byte-map",
    "collections/byte-map/linear/1.0.0": "collections/byte-map/linear",
    "collections/byte-view-keys/1.0.0": "collections/byte-view-keys",
    "collections/byte-view-keys/inline/1.0.0": "collections/byte-view-keys/inline",
    "memory/bytes/1.0.0": "memory/bytes",
    "memory/bytes/inline/1.0.0": "memory/bytes/inline",
}


def invoke(compiler, package, action, *arguments):
    return subprocess.run(
        [compiler, action, package, *arguments],
        env=OFFLINE, text=True, capture_output=True, timeout=120,
    )


def succeed(result):
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout


def prepare(package):
    package.mkdir()
    for name in ("package.truss", "main.truss"):
        shutil.copyfile(HERE / name, package / name)
    for coordinate, source in RELEASES.items():
        shutil.copytree(LIBRARY / source, package / "packages/truss" / coordinate)


def verify_heap(c0, package, image):
    receipt = succeed(invoke(c0, package, "verify", "--image", image, "--heap"))
    expected = [
        "verified 14 closed linked heap scenarios",
        "scenario all allocations succeed, 13 mapped, 13 released, exit 0",
    ]
    for request, status in enumerate((10, 11, 11, 12, 12, 13, 13, 14, 14, 32, 32, 45, 46), start=1):
        expected.append(
            f"scenario allocation request {request} fails, "
            f"{request - 1} mapped, {request - 1} released, exit {status}"
        )
    if any(line not in receipt.splitlines() for line in expected):
        raise AssertionError(receipt)
    print(receipt, end="")


def replace(provider, original, before, after):
    if original.count(before) != 1:
        raise AssertionError(before)
    provider.write_text(original.replace(before, after))


def check_mutations(compiler, package, image):
    provider = package / PROVIDER
    original = provider.read_text()
    for before, after in (
        ("rows[index] = rows[source]", "rows[index] = rows[index]"),
        ("let reclaimed = arena.len - compact_bytes.len", "let reclaimed: UInt64 = 0"),
        (
            "B.copy(&mutable destination[at..end], 0, source, offset, length);",
            "B.copy(&mutable destination[at..end], 0, source, 0, length);",
        ),
    ):
        replace(provider, original, before, after)
        succeed(invoke(compiler, package, "lock"))
        result = invoke(compiler, package, "check", "--diagnostic-format=json")
        if result.returncode == 0:
            raise AssertionError("source verification accepted a changed provider")
        code = json.loads(result.stderr)["code"]
        if not code.startswith("proof.") or code == "proof.budget":
            raise AssertionError(result.stdout + result.stderr)
        if invoke(compiler, package, "check", "--replay-only").returncode == 0:
            raise AssertionError("changed provider replayed an earlier proof")

    replace(
        provider, original,
        "copy_window(&mutable packed_bytes, at, arena, row.offset, row.length)",
        "copy_window(&mutable packed_bytes, at, arena, 0, row.length)",
    )
    succeed(invoke(compiler, package, "lock"))
    succeed(invoke(compiler, package, "build"))
    succeed(invoke(compiler, package, "check", "--replay-only"))
    result = subprocess.run([image], env=OFFLINE, timeout=10)
    if result.returncode != 37:
        raise AssertionError(f"a wrong compaction source span should fail the association oracle, exit {result.returncode}")

def main():
    c0, c2 = (Path(argument).resolve(strict=True) for argument in sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="truss-byte-map-removal-") as output:
        root = Path(output)
        proof = root / "caller.proof"
        locks = []
        for name, compiler in (("c0", c0), ("c2", c2)):
            package = root / name
            prepare(package)
            succeed(invoke(compiler, package, "lock"))
            succeed(invoke(compiler, package, "build"))
            succeed(invoke(compiler, package, "check", "--replay-only"))
            image = package / "build" / TARGET / "byte-map-removal"
            locks.append((package / "package.lock").read_bytes())
            if name == "c0":
                succeed(invoke(c0, package, "prove-caller", "-o", proof))
            else:
                evidence = proof.read_bytes()
                if not evidence.startswith(b"TRUSCP\x02\0"):
                    raise AssertionError("expected version-two caller evidence")
                pin = hashlib.sha256(evidence).hexdigest()
                report = succeed(invoke(c0, package, "check-caller", "--caller-evidence", proof, "--caller-pin", pin))
                if f"caller-sha256 {pin}" not in report:
                    raise AssertionError(report)
                verify_heap(c0, package, image)
            check_mutations(compiler, package, image)
        if locks[0] != locks[1]:
            raise AssertionError("byte-map removal locks differ between compilers")


if __name__ == "__main__":
    main()
