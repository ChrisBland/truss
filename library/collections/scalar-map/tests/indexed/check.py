"""Relink exact scalar-map callers against the linear and chained providers."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
COLLECTIONS = HERE.parents[2]
OFFLINE = {**os.environ, "PATH": "/nonexistent"}
TARGET = "aarch64-apple-darwin"
PROGRAM = "indexed-scalar-map-consumer"
VERSION = "1.0.0"
BINDINGS = ("linear", "hash")
RELEASES = {
    "collections/scalar-keys/1.0.0": "scalar-keys",
    "collections/vec/1.0.0": "vec",
    "collections/vec/inline/1.0.0": "vec/inline",
}
FAILURES = {
    "linear": (4, 5, 10, 11, 12, 20, 21, 22),
    "hash": (4, 5, 10, 10, 11, 11, 12, 12, 20, 20, 21, 21, 22, 22),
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


def pin(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def prepare(package, kind, stage=False, *,
            source=HERE / "fixture.truss"):
    package.mkdir()
    (package / "package.truss").write_text(f'''package "{PROGRAM}" {{
    requires ScalarMap from "truss/collections/scalar-map" version "{VERSION}"
    bind ScalarMap to provider "truss/collections/scalar-map/{kind}" version "{VERSION}"
}}
''')
    shutil.copyfile(source, package / "main.truss")
    if stage:
        law = "direct" if kind == "linear" else "ordered"
        releases = {
            **RELEASES,
            f"scalar-map/{VERSION}": f"scalar-map/{VERSION}",
            f"collections/scalar-map/{kind}/{VERSION}": f"scalar-map/{kind}",
            f"collections/scalar-keys/{law}/1.0.0": f"scalar-keys/{law}",
        }
        for target, source in releases.items():
            shutil.copytree(COLLECTIONS / source, package / "packages/truss" / target)


def build(compiler, package):
    succeed(invoke(compiler, package, "lock"))
    succeed(invoke(compiler, package, "build"))
    succeed(invoke(compiler, package, "check", "--replay-only"))
    return package / "build" / TARGET / PROGRAM


def check_heap(report, failures):
    count = len(failures)
    lines = [
        f"verified {count + 1} closed linked heap scenarios",
        f"scenario all allocations succeed, {count} mapped, {count} released, exit 0",
    ]
    for index, exit_code in enumerate(failures):
        lines.append(
            f"scenario allocation request {index + 1} fails, {index} mapped, {index} released, exit {exit_code}"
        )
    if any(line not in report.splitlines() for line in lines):
        raise AssertionError(report)


def publish(c0, package, image, output, kind):
    report = succeed(invoke(c0, package, "publish-provider", "--heap", "--image", image, "-o", output))
    if not output.read_bytes().startswith(b"TRUSPR\x06\0aarch64-apple-darwin\x02"):
        raise AssertionError("expected a version-six heap release with the stack and indirect-result ABI")
    if f"provider-sha256 {pin(output)}" not in report.splitlines():
        raise AssertionError(report)
    check_heap(report, FAILURES[kind])


def change(provider, original, before, after):
    if original.count(before) != 1:
        raise AssertionError(before)
    provider.write_text(original.replace(before, after))


def check_index_mutations(c0, c2, package, image):
    provider = package / f"packages/truss/collections/scalar-map/hash/{VERSION}/hash_scalar_map.truss"
    original = provider.read_text()
    change(
        provider, original,
        "let index = locate<Key, Value>(rows, buckets, key)",
        "let index = hint<Key, Value>(rows, buckets, key)",
    )
    for compiler in (c0, c2):
        succeed(invoke(compiler, package, "lock"))
        rejected = invoke(compiler, package, "check", "--diagnostic-format=json")
        if rejected.returncode == 0:
            raise AssertionError("exact lookup accepted an unchecked index hint")
        diagnostic = json.loads(rejected.stderr)
        if not diagnostic["code"].startswith("proof.") or diagnostic["code"] == "proof.budget":
            raise AssertionError(rejected.stderr)
        if invoke(compiler, package, "check", "--replay-only").returncode == 0:
            raise AssertionError("changed provider accepted the previous strict proof")

    change(provider, original, "let next = slots[home].head", "let next: UInt64 = 0")
    succeed(invoke(c2, package, "lock"))
    succeed(invoke(c2, package, "build"))
    succeed(invoke(c2, package, "check", "--replay-only"))
    result = subprocess.run([image], env=OFFLINE, timeout=10)
    if result.returncode != 38:
        raise AssertionError(f"losing the collision link should fail the probe oracle, exit {result.returncode}")


def check_rebuild_mutations(c0, c2, package, caller):
    provider = package / f"packages/truss/collections/scalar-map/hash/{VERSION}/hash_scalar_map.truss"
    original = provider.read_text()
    edits = (
        ("slots[row] = ScalarBucket { head: row + 1, next: next }",
         "slots[row] = ScalarBucket { head: row, next: next }"),
        ("invariant forall(bucket, slots.len, slots[bucket].head <= index)",
         "invariant forall(bucket, slots.len, slots[bucket].head <= rows.len)"),
        ("row) }\n        let next = slots[home].head",
         "row) }\n        let next: UInt64 = 0"),
    )
    for before, after in edits:
        change(provider, original, before, after)
        for compiler in (c0, c2):
            succeed(invoke(compiler, package, "lock"))
            rejected = invoke(compiler, package, "check", "--diagnostic-format=json")
            if rejected.returncode == 0:
                raise AssertionError(f"invalid rebuilt index accepted: {before}")
            diagnostic = json.loads(rejected.stderr)
            if not diagnostic["code"].startswith("proof.") or diagnostic["code"] == "proof.budget":
                raise AssertionError(rejected.stderr)
            if invoke(compiler, package, "check", "--replay-only").returncode == 0:
                raise AssertionError("changed rebuild accepted the previous strict proof")
        rejected = invoke(c0, package, "check-caller",
                          "--caller-evidence", caller, "--caller-pin", pin(caller))
        if rejected.returncode == 0 or "provider verification failed" not in rejected.stderr:
            raise AssertionError(rejected.stdout + rejected.stderr)
    provider.write_text(original)


def check_public_frames(c0, c2, root):
    caller = root / "public-frame.caller"
    source = HERE / "public-frame/fixture.truss"
    caller_pin = None
    for kind in BINDINGS:
        package = root / f"frame-publish-{kind}"
        prepare(package, kind, stage=True, source=source)
        build(c0, package)
        build(c2, package)
        if caller_pin is None:
            succeed(invoke(c0, package, "prove-caller", "-o", caller))
            if not caller.read_bytes().startswith(b"TRUSCP\x02\0"):
                raise AssertionError("expected version-two portable caller evidence")
            caller_pin = pin(caller)
        replay = succeed(invoke(c0, package, "check-caller", "--caller-evidence", caller,
                                "--caller-pin", caller_pin))
        if f"caller-sha256 {caller_pin}" not in replay.splitlines() or pin(caller) != caller_pin:
            raise AssertionError(replay)

        provider = package / f"packages/truss/collections/scalar-map/{kind}/{VERSION}/{kind}_scalar_map.truss"
        original = provider.read_text()
        edits = (
            ("if index < current.len {\n            write_at<Key, Value>",
             """if index < current.len {
            if index != 0 {
                let retained = current[0]
                current[0] = ScalarEntry { key: retained.key, value: value }
            }
            write_at<Key, Value>"""),
            ("        let added = initialize_next(current, ScalarEntry { key: key, value: value })",
             """        if current.len > 0 {
            let retained = current[0]
            current[0] = ScalarEntry { key: retained.key, value: value }
        }
        let added = initialize_next(current, ScalarEntry { key: key, value: value })"""),
        )
        for before, after in edits:
            change(provider, original, before, after)
            for compiler in (c0, c2):
                succeed(invoke(compiler, package, "lock"))
                rejected = invoke(compiler, package, "check", "--diagnostic-format=json")
                if rejected.returncode == 0:
                    raise AssertionError(f"{kind} accepted corruption of a retained row")
                diagnostic = json.loads(rejected.stderr)
                if not diagnostic["code"].startswith("proof.") or diagnostic["code"] == "proof.budget":
                    raise AssertionError(rejected.stderr)
        provider.write_text(original)

        print(f"{kind} public scalar-map frame replayed caller-sha256 {caller_pin}")


def check_generic_preservation(c0, c2, root, name):
    source = HERE / f"{name}/fixture.truss"
    caller = root / f"{name}.caller"
    caller_pin = None
    locks = []
    for kind in BINDINGS:
        package = root / f"{name}-{kind}"
        prepare(package, kind, stage=True, source=source)
        build(c0, package)
        build(c2, package)
        locks.append((package / "package.lock").read_bytes())
        if caller_pin is None:
            succeed(invoke(c0, package, "prove-caller", "-o", caller))
            caller_pin = pin(caller)
        replay = succeed(invoke(c0, package, "check-caller", "--caller-evidence", caller,
                                "--caller-pin", caller_pin))
        if f"caller-sha256 {caller_pin}" not in replay.splitlines() or pin(caller) != caller_pin:
            raise AssertionError(replay)
        print(f"{kind} {name} replayed caller-sha256 {caller_pin}")
    if locks[0] == locks[1]:
        raise AssertionError(f"{name} must replay under different provider locks")


def check_put_adapter(c0, c2, root):
    original = (HERE / "generic-put/fixture.truss").read_text()
    replacement = "Success(updated) => if updated.replaced { Success(updated) } else { Error(Success(updated)) },"
    old_witness = "                and exists(chosen, old(rows.len), old(rows[chosen].key) == key, updated.index)\n"
    suffix = ("                and same_elements_range(updated.rows, old(rows), to_natural(updated.index) + 1,\n"
              "                    old(rows.len) - to_natural(updated.index) - 1)\n")
    edits = (
        (replacement, "Success(updated) => if updated.replaced { Error(Success(updated)) } else { Success(updated) },"),
        (old_witness, ""),
        (suffix, ""),
    )
    for kind in ("linear", "hash"):
        package = root / f"generic-put-{kind}"
        program = package / "main.truss"
        for before, after in edits:
            change(program, original, before, after)
            for compiler in (c0, c2):
                if invoke(compiler, package, "check", "--replay-only").returncode == 0:
                    raise AssertionError("changed replacement proof accepted the original receipt")
                rejected = invoke(compiler, package, "check", "--diagnostic-format=json")
                if rejected.returncode == 0:
                    raise AssertionError(f"{kind} accepted invalid replacement evidence")
                if json.loads(rejected.stderr)["code"] not in (
                    "proof.assertion", "proof.postcondition", "proof.unestablished",
                ):
                    raise AssertionError(rejected.stderr)
        program.write_text(original)


def check_prefix_frames(c0, c2, package):
    package.mkdir()
    (package / "package.truss").write_text(f'package "{PROGRAM}" {{}}\n')
    source = package / "main.truss"
    original = (HERE / "prefix-frame/main.truss").read_text()
    source.write_text(original)
    for compiler in (c0, c2):
        build(compiler, package)

    assertion = "    proof { assert forall(index, 1, kept[index] == 0) }"
    if original.count(assertion) != 1:
        raise AssertionError(assertion)
    edits = {
        "short range": original.replace(assertion, assertion.replace("index, 1", "index, 2")),
        "shifted range": original.replace("old(original), 0, 1)", "old(original), 1, 1)")
                                 .replace("output[1] = 1", "output[0] = 1"),
        "overlapping write": original.replace(assertion, f"{assertion}\n    kept[0] = 1\n{assertion}"),
    }
    for label, changed in edits.items():
        if changed == original:
            raise AssertionError(label)
        source.write_text(changed)
        for compiler in (c0, c2):
            if invoke(compiler, package, "check", "--replay-only").returncode == 0:
                raise AssertionError(f"{label} accepted the original proof")
            rejected = invoke(compiler, package, "check", "--diagnostic-format=json")
            if rejected.returncode == 0 or json.loads(rejected.stderr)["code"] != "proof.assertion":
                raise AssertionError(f"{label}: {rejected.stdout}{rejected.stderr}")


def check_split_frames(c0, c2, package):
    package.mkdir()
    (package / "package.truss").write_text(f'package "{PROGRAM}" {{}}\n')
    source = package / "main.truss"
    original = (HERE / "split-frame/main.truss").read_text()
    source.write_text(original)
    for compiler in (c0, c2):
        build(compiler, package)

    assertion = "        assert forall(at, upper, current[at] != key)"
    right = ("        and same_elements_range(result, old(input), to_natural(pivot) + 1, "
             "old(input.len) - to_natural(pivot) - 1)\n")
    middle = " and result[pivot] == new"
    if any(original.count(text) != 1 for text in (assertion, right, middle)):
        raise AssertionError("split frame fixture changed")
    edits = {
        "lost suffix frame": original.replace(right, ""),
        "one-row gap": original.replace(right, right.replace("+ 1", "+ 2").replace("- 1", "- 2"))
                               .replace("requires pivot < input.len",
                                        "requires to_natural(pivot) + 1 < input.len"),
        "unknown changed value": original.replace(middle, "").replace("        assert current[pivot] != key\n", ""),
        "overlapping write": original.replace("let current = replace", "let mutable current = replace")
                                     .replace(assertion, f"{assertion}\n    }}\n    current[pivot] = key\n    proof {{\n{assertion}"),
        "short old prefix": original.replace("and forall(at, upper, input[at] != key)",
                                             "and upper > 0 and forall(at, upper - 1, input[at] != key)"),
    }
    for label, changed in edits.items():
        if changed == original:
            raise AssertionError(label)
        source.write_text(changed)
        for compiler in (c0, c2):
            if invoke(compiler, package, "check", "--replay-only").returncode == 0:
                raise AssertionError(f"{label} accepted the original proof")
            rejected = invoke(compiler, package, "check", "--diagnostic-format=json")
            if rejected.returncode == 0 or json.loads(rejected.stderr)["code"] != "proof.assertion":
                raise AssertionError(f"{label}: {rejected.stdout}{rejected.stderr}")


def check_storage_range_extent(c0, c2, package):
    package.mkdir()
    fixture = HERE / "range-extent"
    for name in ("package.truss", "package.lock"):
        shutil.copyfile(fixture / name, package / name)
    source = package / "main.truss"
    original = (fixture / source.name).read_text()
    change(source, original, "old(owner), 1, 0)", "old(owner), 1, 1)")
    for compiler, expected in ((c0, "proof.unestablished"), (c2, "proof.postcondition")):
        rejected = invoke(compiler, package, "check", "--diagnostic-format=json")
        if rejected.returncode == 0 or json.loads(rejected.stderr)["code"] != expected:
            raise AssertionError(rejected.stdout + rejected.stderr)


def main():
    c0, c2 = (Path(argument).resolve(strict=True) for argument in sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="truss-indexed-scalar-map-") as temp:
        root = Path(temp)
        caller = root / "caller.proof"
        with tempfile.TemporaryDirectory(prefix="publishers-", dir=root) as publishers:
            for kind in BINDINGS:
                package = Path(publishers) / kind
                prepare(package, kind, stage=True)
                build(c0, package)
                image = build(c2, package)
                if kind == "linear":
                    succeed(invoke(c0, package, "prove-caller", "-o", caller))
                    if not caller.read_bytes().startswith(b"TRUSCP\x02\0"):
                        raise AssertionError("expected version-two portable caller evidence")
                publish(c0, package, image, root / f"{kind}.release", kind)
                if kind == "hash":
                    check_index_mutations(c0, c2, package, image)
                    check_rebuild_mutations(c0, c2, package, caller)

        caller_pin = pin(caller)
        locks = []
        for kind in BINDINGS:
            package = root / f"consumer-{kind}"
            prepare(package, kind)
            release = root / f"{kind}.release"
            succeed(invoke(c0, package, "lock-providers", "--artifact", release, "--pin", pin(release)))
            locks.append((package / "package.lock").read_bytes())
            image = package / "linked"
            report = succeed(invoke(
                c0, package, "link-providers", "--compiler", c2, "--artifact", release,
                "--caller-evidence", caller, "--caller-pin", caller_pin, "-o", image,
            ))
            if f"caller-sha256 {caller_pin}" not in report.splitlines() or "replayed publisher heap evidence" not in report:
                raise AssertionError(report)
            check_heap(report, FAILURES[kind])
            if (package / "packages").exists() or pin(caller) != caller_pin:
                raise AssertionError("consumer depended on local provider sources or changed the caller proof")
            subprocess.run([image], env=OFFLINE, check=True, timeout=10)
            print(f"{kind} indexed scalar map replayed caller-sha256 {caller_pin}")
        if len(set(locks)) != len(BINDINGS):
            raise AssertionError("changing the selected map provider did not change the approved native lock")
        check_public_frames(c0, c2, root)
        for case in ("generic-append", "generic-replace", "generic-put"):
            check_generic_preservation(c0, c2, root, case)
        check_put_adapter(c0, c2, root)
        check_prefix_frames(c0, c2, root / "prefix-frame")
        check_split_frames(c0, c2, root / "split-frame")
        check_storage_range_extent(c0, c2, root / "frame-extent")


if __name__ == "__main__":
    main()
