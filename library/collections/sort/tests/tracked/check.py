"""Audit portable caller identity and mutations of the tracked Sort release."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FIXTURE = Path(__file__).resolve().parent
LIBRARY = FIXTURE.parents[3]
RELEASES = {
    ("sort", "1.0.0"): LIBRARY / "collections/sort",
    ("inline-sort", "1.0.0"): LIBRARY / "collections/sort/inline",
    ("bytes", "1.0.0"): LIBRARY / "memory/bytes",
    ("inline-bytes", "1.0.0"): LIBRARY / "memory/bytes/inline",
}
ENV = {**os.environ, "PATH": "/nonexistent"}
PROVIDER = "packages/truss/collections/sort/inline/1.0.0/inline_sort.truss"
CONTRACT = "packages/truss/collections/sort/1.0.0/sort.truss"
TRACK_POSITION = "if tracked == first { second } else if tracked == second { first } else { tracked }"
TRACK_RETURN = f"        {TRACK_POSITION}"


def run(compiler, operation, package, *options, check=True):
    return subprocess.run([compiler, operation, package, *options],
                          env=ENV, check=check, capture_output=True, text=True, timeout=90)


def prepare(package, installed_store):
    package.mkdir()
    for source in sorted(FIXTURE.glob("*.truss")):
        shutil.copyfile(source, package / source.name)
    for (name, version), source in RELEASES.items():
        if installed_store:
            source = installed_store / "truss" / name / version
        shutil.copytree(source, package / "packages" / "truss" / name / version)


def change(package, path, original, replacement):
    file = package / path
    source = file.read_text()
    assert source.count(original) == 1
    file.write_text(source.replace(original, replacement, 1))


def native(compiler, package):
    run(compiler, "lock", package)
    run(compiler, "build", package)
    run(compiler, "check", package, "--replay-only")
    image = package / "build" / "aarch64-apple-darwin" / "tracked-byte-sort"
    subprocess.run([image], env=ENV, check=True, timeout=15)


def reject(compiler, package, installed_store, path, original, replacement, codes):
    prepare(package, installed_store)
    change(package, path, original, replacement)
    run(compiler, "lock", package)
    failure = run(compiler, "check", package, "--diagnostic-format=json", check=False)
    assert failure.returncode, failure
    assert json.loads(failure.stderr)["code"] in codes, failure


def verify(bootstrap, self_hosted, root, installed_store):
    initial = root / "original"
    prepare(initial, installed_store)
    run(bootstrap, "lock", initial)

    caller = root / "tracked.caller"
    run(bootstrap, "prove-caller", initial, "-o", caller)
    pin = hashlib.sha256(caller.read_bytes()).hexdigest()

    alternate = root / "alternate"
    prepare(alternate, installed_store)
    change(alternate, PROVIDER, TRACK_RETURN,
           f"        let position = {TRACK_POSITION}\n        position")
    native(self_hosted, alternate)
    checked = run(bootstrap, "check-caller", alternate, "--caller-evidence", caller, "--caller-pin", pin)
    assert f"caller-sha256 {pin}" in checked.stdout, checked

    for index, compiler in enumerate((bootstrap, self_hosted)):
        reject(compiler, root / f"detach-{index}", installed_store,
               PROVIDER, "        keys[second] = held", "        keys[second] = following",
               {"proof.postcondition", "proof.unestablished"})
        reject(compiler, root / f"forge-{index}", installed_store, PROVIDER, TRACK_RETURN, "        first",
               {"proof.postcondition", "proof.unestablished"})
        reject(compiler, root / f"reverse-bytes-{index}", installed_store, PROVIDER,
               "bytes[left.offset + matched] < bytes[right.offset + matched]",
               "bytes[left.offset + matched] > bytes[right.offset + matched]",
               {"proof.postcondition", "proof.unestablished"})
        reject(compiler, root / f"weaken-{index}", installed_store, CONTRACT,
               "                        and keys[position].length == old(keys[tracked].length)\n", "",
               {"proof.assertion"})
    print(f"verified tracked descriptor with caller-sha256 {pin}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--staged-store", type=Path)
    args = parser.parse_args()
    bootstrap = args.bootstrap.resolve(strict=True)
    self_hosted = args.self_hosted.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="truss-sort-tracked-") as scratch:
        verify(bootstrap, self_hosted, Path(scratch), args.staged_store)


if __name__ == "__main__":
    main()
