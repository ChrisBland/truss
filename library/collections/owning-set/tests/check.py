"""Publish and relink the owning set with both statically selected key laws."""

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
    "collections/owning-set/1.0.0": "collections/owning-set",
    "collections/owning-set/linear/1.0.0": "collections/owning-set/linear",
    "collections/byte-keys/1.0.0": "collections/byte-keys",
    "collections/byte-keys/packed/1.0.0": "collections/byte-keys/packed",
    "collections/record-keys/1.0.0": "collections/record-keys",
    "collections/record-keys/packed/1.0.0": "collections/record-keys/packed",
    "collections/vec/1.0.0": "collections/vec",
    "collections/vec/inline/1.0.0": "collections/vec/inline",
    "memory/bytes/1.0.0": "memory/bytes",
    "memory/bytes/inline/1.0.0": "memory/bytes/inline",
    "encoding/byte-order/1.0.0": "encoding/byte-order",
    "encoding/byte-order/inline/1.0.0": "encoding/byte-order/inline",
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


def prepare(package, dependencies=True):
    package.mkdir()
    for name in ("package.truss", "main.truss"):
        shutil.copyfile(HERE / name, package / name)
    if dependencies:
        for coordinate, source in RELEASES.items():
            shutil.copytree(LIBRARY / source, package / "packages" / "truss" / coordinate)


def check_heap_report(receipt):
    expected = [
        "verified 5 closed linked heap scenarios",
        "scenario all allocations succeed, 4 mapped, 4 released, exit 0",
    ]
    for request, status in enumerate((10, 11, 10, 11), start=1):
        expected.append(
            f"scenario allocation request {request} fails, "
            f"{request - 1} mapped, {request - 1} released, exit {status}"
        )
    if any(line not in receipt.splitlines() for line in expected):
        raise AssertionError(receipt)


def rejects_mutations(compiler, package):
    modules = package / "packages" / "truss"
    set_provider = modules / "collections/owning-set/linear/1.0.0/linear_owning_set.truss"
    key_provider = modules / "collections/byte-keys/packed/1.0.0/packed_byte_keys.truss"
    limit = "        if keys.len >= limit or keys.len >= MAX_KEYS {"
    reserve = "        let mutable ready = match V.reserve_extra<SetEntry>(keys, 1, MAX_KEYS) {"
    wrong_request = (
        "        if keys.len == keys.capacity {\n"
        "            match allocate<UInt8>(1) {\n"
        "                Success(temporary) => release_storage(temporary),\n"
        "                Error(reason) => { return InsertFailed(keys, reason) },\n"
        "            }\n"
        "        }\n"
    )
    mutations = (
        (
            set_provider, limit,
            "        if keys.len >= limit or keys.len >= MAX_KEYS or keys.len < keys.capacity {",
        ),
        (set_provider, reserve, wrong_request + reserve),
        (
            set_provider, "return InsertFailed(failure.original, reason)",
            "return InsertFailed(failure.original, OutOfMemory)",
        ),
        (
            set_provider, "initialize_next(ready, SetEntry { key: key })",
            "initialize_next(ready, SetEntry { key: 1 })",
        ),
        (
            set_provider, "        let position = ready.len",
            "        if ready.len != 0 { ready[0] = SetEntry { key: key } }\n        let position = ready.len",
        ),
        (set_provider, "updated[index] = updated[last]", "updated[index] = SetEntry { key: 0 }"),
        (
            set_provider, "        pop_initialized(updated);",
            "        if index != 0 and last != 0 { updated[0] = SetEntry { key: key } }\n"
            "        pop_initialized(updated);",
        ),
        (key_provider, "Order.read_big_64(key)", "Order.read_little_64(key)"),
    )
    for provider, before, after in mutations:
        original = provider.read_text()
        if original.count(before) != 1:
            raise AssertionError(before)
        try:
            provider.write_text(original.replace(before, after))
            succeed(invoke(compiler, package, "lock"))
            result = invoke(compiler, package, "check", "--diagnostic-format=json")
            codes = ('"code":"proof.postcondition"', '"code":"proof.unestablished"')
            if result.returncode == 0 or not any(code in result.stderr for code in codes):
                raise AssertionError(after + "\n" + result.stdout + result.stderr)
            if invoke(compiler, package, "check", "--replay-only").returncode == 0:
                raise AssertionError("changed provider replayed an earlier proof")
        finally:
            provider.write_text(original)


def run_suite(root, c0, c2):
    proof = root / "caller.proof"
    release = root / "owning-set.release"
    locks = []
    with tempfile.TemporaryDirectory(prefix="publisher-", dir=root) as publishers:
        for name, compiler in (("c0", c0), ("c2", c2)):
            package = Path(publishers) / name
            prepare(package)
            succeed(invoke(compiler, package, "lock"))
            succeed(invoke(compiler, package, "build"))
            succeed(invoke(compiler, package, "check", "--replay-only"))
            image = package / "build" / TARGET / "owning-set-consumer"
            locks.append((package / "package.lock").read_bytes())
            if name == "c0":
                succeed(invoke(c0, package, "prove-caller", "-o", proof))
                evidence = proof.read_bytes()
                if not evidence.startswith(b"TRUSCP\x02\0"):
                    raise AssertionError("expected version-two caller evidence")
                caller_pin = hashlib.sha256(evidence).hexdigest()
            else:
                report = succeed(
                    invoke(c0, package, "check-caller", "--caller-evidence", proof, "--caller-pin", caller_pin)
                )
                if f"caller-sha256 {caller_pin}" not in report:
                    raise AssertionError(report)
                check_heap_report(succeed(invoke(
                    c0, package, "publish-provider", "--image", image, "--heap", "-o", release,
                )))
            rejects_mutations(compiler, package)
    if locks[0] != locks[1]:
        raise AssertionError("owning-set locks differ between compilers")

    release_pin = hashlib.sha256(release.read_bytes()).hexdigest()
    consumer = root / "consumer"
    prepare(consumer, dependencies=False)
    succeed(invoke(c0, consumer, "lock-providers", "--artifact", release, "--pin", release_pin))
    linked = consumer / "linked"
    report = succeed(invoke(
        c0, consumer, "link-providers", "--compiler", c2, "--artifact", release,
        "--caller-evidence", proof, "--caller-pin", caller_pin, "-o", linked,
    ))
    if f"caller-sha256 {caller_pin}" not in report or "replayed publisher heap evidence\n" not in report:
        raise AssertionError(report)
    check_heap_report(report)
    if (consumer / "packages").exists() or hashlib.sha256(proof.read_bytes()).hexdigest() != caller_pin:
        raise AssertionError("consumer depended on local sources or changed the caller proof")
    subprocess.run([linked], env=OFFLINE, check=True, timeout=10)
    print(f"owning set replayed caller-sha256 {caller_pin}")


def main():
    c0, c2 = (Path(argument).resolve(strict=True) for argument in sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="truss-owning-set-") as output:
        run_suite(Path(output), c0, c2)


if __name__ == "__main__":
    main()
