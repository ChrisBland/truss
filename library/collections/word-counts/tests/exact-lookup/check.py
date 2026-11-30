"""Check the checked linear lookup and reject false hits and misses in the provider."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CHECKOUT = HERE.parents[4]
PROVIDER = "packages/truss/collections/word-counts/linear/1.0.0/linear_word_counts.truss"
OFFLINE = {**os.environ, "PATH": "/nonexistent"}


def run(tool, operation, package, *args, **kwargs):
    return subprocess.run([tool, operation, package, *args], env=OFFLINE,
                          capture_output=True, text=True, timeout=120, **kwargs)


def check(tool, package, bootstrap):
    package.mkdir()
    for name in ("package.truss", "package.lock", "main.truss", "queries.truss"):
        shutil.copyfile(HERE / name, package / name)
    subprocess.run(
        [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", package],
        check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(CHECKOUT)}, timeout=120,
    )
    for operation, args in (("build", ()), ("check", ("--replay-only",))):
        outcome = run(tool, operation, package, *args)
        assert outcome.returncode == 0, outcome.stdout + outcome.stderr
    image = package / "build/aarch64-apple-darwin/word-counts-shared-absence"
    subprocess.run([image], env=OFFLINE, check=True, timeout=15)

    provider = package / PROVIDER
    original = provider.read_text()
    hit = "return Some(CountHit { index: index, offset: entry.offset, count: entry.count })"
    for mutation in ("return None", hit.replace("count: entry.count", "count: 0")):
        assert original.count(hit) == 1
        provider.write_text(original.replace(hit, mutation))
        outcome = run(tool, "lock", package)
        assert outcome.returncode == 0, outcome.stdout + outcome.stderr
        outcome = run(tool, "check", package, "--diagnostic-format=json")
        assert outcome.returncode != 0, outcome.stdout
        assert json.loads(outcome.stderr)["code"].startswith("proof."), outcome.stderr
        assert run(tool, "check", package, "--replay-only").returncode != 0
    print(f"{tool}: checked exact linear hits and misses, replay and provider mutations", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, nargs="+")
    parser.add_argument("--bootstrap", type=Path, help="fetch dependencies when using a raw self-hosted compiler")
    args = parser.parse_args()
    bootstrap = (args.bootstrap or args.compiler[0]).resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="truss-word-lookup-") as directory:
        for index, tool in enumerate(args.compiler):
            check(tool.resolve(strict=True), Path(directory) / str(index), bootstrap)


if __name__ == "__main__":
    main()
