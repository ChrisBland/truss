"""Check owning byte-key lookups, real collisions, and allocation rollback."""

import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[2]
OFFLINE = {**os.environ, "PATH": "/nonexistent"}
TARGET = "aarch64-apple-darwin"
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
        shutil.copytree(LIBRARY / source, package / "packages" / "truss" / coordinate)


def verify_heap(c0, package, image):
    receipt = succeed(invoke(c0, package, "verify", "--image", image, "--heap"))
    expected = [
        "verified 8 closed linked heap scenarios",
        "scenario all allocations succeed, 7 mapped, 7 released, exit 0",
    ]
    for request, status in enumerate((10, 11, 11, 12, 12, 13, 13), start=1):
        expected.append(
            f"scenario allocation request {request} fails, "
            f"{request - 1} mapped, {request - 1} released, exit {status}"
        )
    if any(line not in receipt.splitlines() for line in expected):
        raise AssertionError(receipt)
    print(receipt, end="")


def rejects_mutations(compiler, package):
    modules = package / "packages" / "truss"
    map_provider = modules / "collections/byte-map/linear/1.0.0/linear_byte_map.truss"
    key_provider = modules / "collections/byte-view-keys/inline/1.0.0/inline_byte_view_keys.truss"
    mutations = (
        (map_provider, "if compared.equal { return Some", "if true { return Some"),
        (
            map_provider, "return Success(ByteTable { rows: rows, arena: arena })",
            "return Error(ReserveFailure { original: ByteTable { rows: rows, arena: arena }, reason: OutOfMemory })",
        ),
        (key_provider, "        ends + tag", "        ends + tag + 1"),
    )
    for provider, before, after in mutations:
        original = provider.read_text()
        if original.count(before) != 1:
            raise AssertionError(before)
        provider.write_text(original.replace(before, after))
        succeed(invoke(compiler, package, "lock"))
        result = invoke(compiler, package, "check")
        if result.returncode == 0 or "source verification" not in result.stderr:
            raise AssertionError(result.stdout + result.stderr)
        if invoke(compiler, package, "check", "--replay-only").returncode == 0:
            raise AssertionError("changed provider replayed an earlier proof")
        provider.write_text(original)


def rejects_missing_copy(compiler, package, image):
    provider = package / "packages/truss/collections/byte-map/linear/1.0.0/linear_byte_map.truss"
    original = provider.read_text()
    before = "B.copy(&mutable ready, offset, key, 0, key.len)"
    if original.count(before) != 1:
        raise AssertionError(before)
    provider.write_text(original.replace(before, "B.copy(&mutable ready, offset, key, 0, 0)"))
    succeed(invoke(compiler, package, "lock"))
    succeed(invoke(compiler, package, "build"))
    succeed(invoke(compiler, package, "check", "--replay-only"))
    result = subprocess.run([image], env=OFFLINE, timeout=10)
    if result.returncode != 23:
        raise AssertionError(f"an uncopied key should fail the replacement oracle, exit {result.returncode}")


def rejects_false_exact_miss(compiler, bootstrap, package):
    package.mkdir()
    fixture = HERE / "exact-lookup"
    for name in ("package.truss", "package.lock", "main.truss"):
        shutil.copyfile(fixture / name, package / name)
    subprocess.run(
        [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", package],
        check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=120,
    )

    binding = next(line.split() for line in (package / "package.lock").read_text().splitlines()
                   if line.startswith("provider ByteMap "))
    coordinate, version = binding[2:4]
    provider = package / "packages" / coordinate / version / "linear_byte_map.truss"
    original = provider.read_text()
    matching_prefix = "                let matched = B.matching_prefix(arena, entry.offset, key)\n"
    if original.count(matching_prefix) != 1:
        raise AssertionError("expected the published exact lookup comparison")
    false_miss = "                if matched == key.len { return None }\n"
    provider.write_text(original.replace(matching_prefix, matching_prefix + false_miss))
    succeed(invoke(compiler, package, "lock"))
    rejected = invoke(compiler, package, "check")
    if rejected.returncode == 0 or "source verification failed" not in rejected.stderr:
        raise AssertionError(rejected.stdout + rejected.stderr)
    print(f"{compiler} rejected a miss for an exact match in {coordinate} {version}")


def main():
    c0, c2 = (Path(argument).resolve(strict=True) for argument in sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="truss-byte-map-") as output:
        root = Path(output)
        proof = root / "caller.proof"
        locks = []
        for name, compiler in (("c0", c0), ("c2", c2)):
            package = root / name
            prepare(package)
            succeed(invoke(compiler, package, "lock"))
            succeed(invoke(compiler, package, "build"))
            succeed(invoke(compiler, package, "check", "--replay-only"))
            image = package / "build" / TARGET / "byte-map-consumer"
            locks.append((package / "package.lock").read_bytes())
            if name == "c0":
                succeed(invoke(c0, package, "prove-caller", "-o", proof))
            else:
                evidence = proof.read_bytes()
                if not evidence.startswith(b"TRUSCP\x02\0"):
                    raise AssertionError("expected version-two caller evidence")
                pin = hashlib.sha256(evidence).hexdigest()
                report = succeed(
                    invoke(c0, package, "check-caller", "--caller-evidence", proof, "--caller-pin", pin)
                )
                if f"caller-sha256 {pin}" not in report:
                    raise AssertionError(report)
                verify_heap(c0, package, image)
            rejects_mutations(compiler, package)
            rejects_false_exact_miss(compiler, c0, root / f"{name}-exact-lookup")
            if name == "c2":
                rejects_missing_copy(compiler, package, image)
        if locks[0] != locks[1]:
            raise AssertionError("byte-map locks differ between compilers")


if __name__ == "__main__":
    main()
