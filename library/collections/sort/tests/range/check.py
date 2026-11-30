"""Reject a mutation of the published byte-key range sort on both compilers."""

import argparse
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
OFFLINE = {**os.environ, "PATH": "/nonexistent"}


def run(compiler, operation, package, *options, **kwargs):
    return subprocess.run([compiler, operation, package, *options],
                          env=OFFLINE, timeout=90, **kwargs)


def check(compiler, package, staged_store):
    package.mkdir()
    for source in FIXTURE.glob("*.truss"):
        shutil.copyfile(source, package / source.name)
    packages = package / "packages" / "truss"
    for (name, version), source in RELEASES.items():
        if staged_store:
            source = staged_store / "truss" / name / version
        shutil.copytree(source, packages / name / version)

    body = packages / "inline-sort" / "1.0.0" / "inline_sort.truss"
    source = body.read_text()
    store = "keys[first] = following"
    assert source.count(store) == 1
    wrong_index = "keys[first] = ByteKey { offset: following.offset, length: following.length, index: MAX_INDEX }"
    body.write_text(source.replace(store, wrong_index))
    run(compiler, "lock", package, check=True)
    rejected = run(compiler, "check", package, capture_output=True, text=True)
    assert rejected.returncode != 0 and "budget" not in rejected.stderr, rejected
    assert "source verification failed" in rejected.stderr, rejected
    print(f"{compiler.name} rejected an out-of-bound descriptor index in the published range sort")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--staged-store", type=Path)
    args = parser.parse_args()
    bootstrap = args.bootstrap.resolve(strict=True)
    compilers = (bootstrap, args.self_hosted.resolve(strict=True))
    with tempfile.TemporaryDirectory(prefix="truss-sort-range-") as scratch:
        for index, compiler in enumerate(compilers):
            check(compiler, Path(scratch) / str(index), args.staged_store)


if __name__ == "__main__":
    main()
