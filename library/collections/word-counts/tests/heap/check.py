"""Independently validate linked allocation and ownership in both WordCounts providers."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[3]
COUNTS = HERE.parents[1]
PROOF_TIMEOUT = 900
OFFLINE = {**os.environ, "PATH": "/nonexistent"}
TARGET = "aarch64-apple-darwin"


def prepare(package, provider, *, rebuild=False):
    package.mkdir()
    (package / "package.truss").write_text(f'''package "word-counts-heap" {{
    requires WordCounts from "truss/collections/word-counts" version "1.0.0"
    bind WordCounts to provider "truss/collections/word-counts/{provider}" version "1.0.0"
}}
''')
    shutil.copyfile(HERE / "observation.truss", package / "observation.truss")
    (package / "main.truss").write_text(
        f"function main() -> UInt8 effects {{ host_io }} {{ run_compositional_observation({str(rebuild).lower()}) }}\n"
    )


def stage(package, provider, staged_store):
    releases = {
        "collections/word-counts/1.0.0": COUNTS,
        f"collections/word-counts/{provider}/1.0.0": COUNTS / provider,
        "memory/bytes/1.0.0": LIBRARY / "memory/bytes",
        "memory/bytes/inline/1.0.0": LIBRARY / "memory/bytes/inline",
        "collections/vec/1.0.0": LIBRARY / "collections/vec",
        "collections/vec/inline/1.0.0": LIBRARY / "collections/vec/inline",
    }
    for coordinate, source in releases.items():
        if staged_store is not None:
            source = staged_store / "truss" / coordinate
        shutil.copytree(source, package / "packages/truss" / coordinate)


def build(compiler, package, *, proof_timeout=60):
    for action in ("lock", "build"):
        subprocess.run([compiler, action, package], env=OFFLINE, check=True, timeout=proof_timeout)
    subprocess.run([compiler, "check", package, "--replay-only"], env=OFFLINE, check=True,
                   timeout=proof_timeout)
    return package / "build" / TARGET / "word-counts-heap"


def check_mapping_scenarios(receipt, mappings, failure_code):
    if mappings is None:
        observed = re.search(
            r"^scenario all allocations succeed, ([1-9][0-9]*) mapped, \1 released, exit 0$",
            receipt, flags=re.MULTILINE,
        )
        assert observed is not None, receipt
        mappings = int(observed[1])
    assert f"verified {mappings + 1} closed linked heap scenarios\n" in receipt, receipt
    assert f"scenario all allocations succeed, {mappings} mapped, {mappings} released, exit 0\n" in receipt, receipt
    for prior in range(mappings):
        failure = f"scenario allocation request {prior + 1} fails, {prior} mapped, {prior} released, exit {failure_code}\n"
        assert failure in receipt, receipt


def check(compiler, verifier, package, provider, staged_store):
    prepare(package, provider)
    stage(package, provider, staged_store)
    timeout = PROOF_TIMEOUT
    image = build(compiler, package, proof_timeout=timeout)
    subprocess.run([image], env=OFFLINE, check=True, timeout=10)
    receipt = subprocess.check_output(
        [verifier, "verify", package, "--image", image, "--heap"],
        env=OFFLINE, text=True, timeout=timeout,
    )
    assert re.search(r"^checked [1-9][0-9]* typed heap element accesses$", receipt, re.MULTILINE), receipt
    check_mapping_scenarios(receipt, None, 4)
    print(receipt, end="")


def pin(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def first_body_offset(release):
    version = release[6]
    assert version in (4, 6)
    header = b"TRUSPR" + bytes((version, 0)) + TARGET.encode()
    assert release.startswith(header)
    offset = len(header) + 1  # call ABI revision

    def count():
        nonlocal offset
        value = int.from_bytes(release[offset:offset + 4], "little")
        offset += 4
        return value

    def skip_fields(fields):
        nonlocal offset
        for _ in range(fields):
            length = count()
            offset += length

    for _ in range(count()):
        skip_fields(3)  # coordinate and manifest
        skip_fields(2 * count())  # path and bytes per source
    skip_fields(1)  # proof certificates
    assert count() > 0
    skip_fields(6)  # provider, contract, and operation
    if version == 6:
        arguments = count()
        offset += 32 * arguments
    skip_fields(1)  # parameter word widths
    offset += 1  # result word width
    assert count() >= 4
    return offset


def check_releases(compiler, verifier, root, staged_store):
    timeout = PROOF_TIMEOUT
    mirror = root / "releases"
    mirror.mkdir()
    proof = mirror / "caller.proof"
    subprocess.run([verifier, "prove-caller", root / "linear", "-o", proof],
                   check=True, env=OFFLINE, timeout=timeout)
    proof_pin = pin(proof)
    with tempfile.TemporaryDirectory(prefix="publish-", dir=root) as scratch:
        for provider in ("linear", "hash"):
            if provider == "linear":
                publisher = root / provider
                image = publisher / "build" / TARGET / "word-counts-heap"
            else:
                publisher = Path(scratch) / provider
                prepare(publisher, provider, rebuild=True)
                stage(publisher, provider, staged_store)
                image = build(compiler, publisher, proof_timeout=timeout)
            release = mirror / f"{provider}.release"
            report = subprocess.check_output(
                [verifier, "publish-provider", publisher, "--heap", "--image", image, "-o", release],
                env=OFFLINE, text=True, timeout=timeout,
            )
            assert f"provider-sha256 {pin(release)}" in report, report
            check_mapping_scenarios(report, None, 4)

    for provider in ("linear", "hash"):
        release = mirror / f"{provider}.release"
        consumer = root / f"consumer-{provider}"
        prepare(consumer, provider)
        lock = [verifier, "lock-providers", consumer, "--artifact"]
        subprocess.run([*lock, release, "--pin", pin(release)], check=True, env=OFFLINE, timeout=timeout)
        image = consumer / "linked"
        report = subprocess.check_output(
            [verifier, "link-providers", consumer, "--artifact", release, "--compiler", compiler,
             "--caller-evidence", proof, "--caller-pin", proof_pin, "-o", image],
            env=OFFLINE, text=True, timeout=timeout,
        )
        assert f"caller-sha256 {proof_pin}" in report and "replayed publisher heap evidence" in report, report
        assert not (consumer / "packages").exists()
        subprocess.run([image], env=OFFLINE, check=True, timeout=10)
        original = root / provider
        original_image = original / "build" / TARGET / "word-counts-heap"
        subprocess.run([verifier, "check-provider", original, "--artifact", release,
                        "--pin", pin(release), "--caller-evidence", proof, "--caller-pin", proof_pin,
                        "--image", original_image], env=OFFLINE, check=True, timeout=timeout,
                       stdout=subprocess.DEVNULL)
        print(f"{provider} owner probe relinked with caller-sha256 {proof_pin}")

    # Approve a new content pin for a body whose checked probe is unchanged.
    # Only replay and native body comparison can reject this change.
    changed = mirror / "changed.release"
    changed_bytes = bytearray(release.read_bytes())
    changed_bytes[first_body_offset(changed_bytes)] ^= 1
    changed.write_bytes(changed_bytes)
    approved_lock = (consumer / "package.lock").read_bytes()
    rejected = subprocess.run([*lock, changed, "--pin", pin(changed)], env=OFFLINE,
                              capture_output=True, text=True, timeout=timeout)
    assert rejected.returncode != 0 and "differ from the checked heap probe" in rejected.stderr, rejected.stderr
    assert (consumer / "package.lock").read_bytes() == approved_lock



def check_strict_bound(compiler, verifier, root, staged_store):
    timeout = PROOF_TIMEOUT
    for provider in ("linear", "hash"):
        with tempfile.TemporaryDirectory(prefix="count-bound-", dir=root) as scratch:
            package = Path(scratch) / provider
            prepare(package, provider)
            stage(package, provider, staged_store)
            contract = package / "packages/truss/collections/word-counts" / "1.0.0/word_counts.truss"
            source = contract.read_text()
            strict = "requires bound < 18446744073709551615 and forall("
            start = source.index("    function observe_bounded_entry(")
            target = source[start:]
            assert target.count(strict) == 1
            contract.write_text(source[:start] + target.replace(strict, "requires forall(", 1))
            for stage_compiler in (verifier, compiler):
                subprocess.run([stage_compiler, "lock", package], env=OFFLINE, check=True, timeout=60)
                rejected = subprocess.run(
                    [stage_compiler, "check", package, "--diagnostic-format=json"],
                    env=OFFLINE, capture_output=True, text=True, timeout=timeout,
                )
                assert rejected.returncode != 0, rejected
                diagnostic = json.loads(rejected.stderr)
                assert diagnostic["code"] == "proof.call-precondition", diagnostic
                assert diagnostic["goal"] == "requires index < input.len and input[index].count < COUNT_LIMIT", diagnostic


def run_suite(compiler, verifier, root, staged_store):
    for provider in ("linear", "hash"):
        check(compiler, verifier, root / provider, provider, staged_store)
    check_releases(compiler, verifier, root, staged_store)
    check_strict_bound(compiler, verifier, root, staged_store)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("verifier", type=Path)
    parser.add_argument("--staged-store", type=Path, help="copy selected releases from an installation")
    parser.add_argument("--output-directory", type=Path, help="retain the checked package and executable files")
    args = parser.parse_args()
    compiler, verifier = args.compiler.resolve(strict=True), args.verifier.resolve(strict=True)
    staged_store = args.staged_store.resolve(strict=True) if args.staged_store else None

    if args.output_directory:
        args.output_directory.mkdir()
        run_suite(compiler, verifier, args.output_directory, staged_store)
    else:
        with tempfile.TemporaryDirectory(prefix="truss-word-counts-heap-") as scratch:
            run_suite(compiler, verifier, Path(scratch), staged_store)


if __name__ == "__main__":
    main()
