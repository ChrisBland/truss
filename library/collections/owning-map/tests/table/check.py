"""Check one map caller with both providers, including linked allocator failures."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
OFFLINE = {**os.environ, "PATH": "/nonexistent"}
TARGET = "aarch64-apple-darwin"


def invoke(compiler, action, package, *flags, success=True):
    result = subprocess.run([compiler, action, package, *flags],
                            capture_output=True, text=True, env=OFFLINE, timeout=180)
    if (result.returncode == 0) != success:
        raise AssertionError(result.stdout + result.stderr)
    return result.stdout if success else result.stderr


def verify_allocations(bootstrap, package, image, failures):
    report = invoke(bootstrap, "verify", package, "--image", image, "--heap")
    count = len(failures)
    expected = [
        f"verified {count + 1} closed linked heap scenarios",
        f"scenario all allocations succeed, {count} mapped, {count} released, exit 0",
    ]
    for prior, exit_code in enumerate(failures):
        expected.append(f"scenario allocation request {prior + 1} fails, "
                        f"{prior} mapped, {prior} released, exit {exit_code}")
    if any(line not in report.splitlines() for line in expected):
        raise AssertionError(report)
    print(report, end="")


def check_rejection(compiler, package, kind):
    provider = package / f"packages/truss/collections/owning-map/{kind}/1.0.0/{kind}_owning_map.truss"
    original = provider.read_text()
    before = "current[found.index] = current[last]"
    if original.count(before) != 1:
        raise AssertionError("could not locate the removal store")
    # Dropping the last row when removal needs to move it loses a different key.
    provider.write_text(original.replace(before, "current[found.index] = current[found.index]"))
    try:
        invoke(compiler, "lock", package)
        diagnostic = invoke(compiler, "check", package, "--diagnostic-format=json", success=False)
        if not json.loads(diagnostic)["code"].startswith("proof."):
            raise AssertionError(diagnostic)
        invoke(compiler, "check", package, "--replay-only", success=False)
    finally:
        provider.write_text(original)
        invoke(compiler, "lock", package)


def check(bootstrap, self_hosted, stage, work):
    caller = work / "caller.proof"
    for kind, failures in (("linear", (20, 21, 22)), ("hash", (20, 20, 21, 21, 22, 22))):
        package = work / kind
        package.mkdir()
        manifest = HERE if kind == "linear" else HERE / "hash"
        shutil.copyfile(manifest / "package.truss", package / "package.truss")
        shutil.copyfile(manifest / "package.lock", package / "package.lock")
        shutil.copyfile(HERE / "fixture.truss", package / "fixture.truss")
        subprocess.run([stage, "--locked", package], check=True)
        for compiler in (bootstrap, self_hosted):
            invoke(compiler, "build", package)
            invoke(compiler, "check", package, "--replay-only")
            image = package / "build" / TARGET / "table-client"
            check_rejection(compiler, package, kind)
            shutil.rmtree(image.parent)
        if kind == "linear":
            invoke(bootstrap, "prove-caller", package, "-o", caller)
        digest = hashlib.sha256(caller.read_bytes()).hexdigest()
        report = invoke(bootstrap, "check-caller", package,
                        "--caller-evidence", caller, "--caller-pin", digest)
        if f"caller-sha256 {digest}" not in report.splitlines():
            raise AssertionError(report)
        print(f"{kind} replayed the map caller {digest}")
        heap_package = work / f"{kind}-heap"
        heap_package.mkdir()
        for name in ("package.truss", "package.lock"):
            shutil.copyfile(manifest / name, heap_package / name)
        shutil.copyfile(HERE / "heap/main.truss", heap_package / "main.truss")
        subprocess.run([stage, "--locked", heap_package], check=True)
        invoke(self_hosted, "build", heap_package)
        invoke(self_hosted, "check", heap_package, "--replay-only")
        image = heap_package / "build" / TARGET / "table-client"
        verify_allocations(bootstrap, heap_package, image, failures)


if __name__ == "__main__":
    tools = [Path(argument).resolve(strict=True) for argument in sys.argv[1:]]
    with tempfile.TemporaryDirectory(prefix="truss-owning-table-") as workspace:
        check(*tools, Path(workspace))
