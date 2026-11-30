"""Check one frame parser's caller receipt and native behavior across Reader bindings."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
ROOT = TESTS.parents[3]
FRAME = b"\x06ABC\0DE"
LARGE_FRAME = bytes([130]) + bytes(range(130))


def prepare_packages(root, bootstrap):
    packages = {}
    for provider in ("memory", "darwin", "interrupted"):
        package = root / provider
        package.mkdir()
        shutil.copyfile(TESTS / "darwin" / "main.truss", package / "main.truss")
        for source in (TESTS / "driver").glob("*.truss"):
            shutil.copyfile(source, package / source.name)
        case = "interrupted-case" if provider == "interrupted" else provider
        shutil.copyfile(TESTS / case / "package.truss", package / "package.truss")
        packages[provider] = package
    private = Path("packages/test/interrupted-reader/1.0.0")
    shutil.copytree(TESTS / "interrupted-case" / private, packages["interrupted"] / private)
    subprocess.run(
        [bootstrap, "fetch", "--offline", "--target", "aarch64-apple-darwin", *packages.values()],
        check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(ROOT)}, timeout=120,
    )
    return packages


def build(compiler, package, replay):
    subprocess.run([compiler, "lock", package], check=True)
    subprocess.run([compiler, "build", package], check=True)
    if replay:
        subprocess.run([compiler, "check", package, "--replay-only"], check=True)
    return package / "build/aarch64-apple-darwin/reader-fixture"


def replay_caller(verifier, packages, evidence):
    subprocess.run([verifier, "prove-caller", packages["memory"], "-o", evidence], check=True)
    receipt = evidence.read_bytes()
    header = b"TRUSCP\x02\0aarch64-apple-darwin"
    if not receipt.startswith(header):
        raise ValueError("expected a newly issued version 2 caller receipt")
    size_at = len(header) + 64  # Caller source and public contract digests.
    start = size_at + 4
    size = int.from_bytes(receipt[size_at:start], "little")
    obligations = receipt[start:start + size]
    if len(obligations) != size or size <= 12 or not obligations.startswith(b"TRAFP"):
        raise ValueError("expected checked affine caller obligations")
    pin = hashlib.sha256(receipt).hexdigest()

    reports = []
    for package in packages.values():
        report = subprocess.check_output([
            verifier, "check-caller", package, "--caller-evidence", evidence, "--caller-pin", pin,
        ], text=True)
        assert evidence.read_bytes() == receipt
        fields = dict(line.split() for line in report.splitlines() if "-sha256 " in line)
        assert fields["caller-sha256"] == pin
        reports.append(fields)
    for key in ("source-sha256", "contract-sha256"):
        assert len({fields[key] for fields in reports}) == 1
    assert len({fields["lock-sha256"] for fields in reports}) == len(packages)
    return pin


def run_case(image, code=0, output=b"", option=None, **kwargs):
    args = [image, option] if option else [image]
    result = subprocess.run(args, capture_output=True, timeout=8, **kwargs)
    actual = result.returncode, result.stdout, result.stderr
    assert actual == (code, output, b""), (image, option, actual)


def check_native(images):
    darwin = images["darwin"]
    # The large regular-file frame exceeds the reader's per-call scratch extent.
    for frame, option in ((FRAME, None), (LARGE_FRAME, "l"), (b"\0", "z")):
        with tempfile.TemporaryFile() as source:
            source.write(frame)
            source.seek(0)
            run_case(darwin, output=frame[1:], option=option, stdin=source)
    for option in ("c", "e", "m"):
        run_case(darwin, code=22, option=option, input=b"")
    for provider in ("memory", "darwin"):
        run_case(images[provider], code=28, input=FRAME, preexec_fn=lambda: os.close(1))

    run_case(images["memory"], output=FRAME[1:], preexec_fn=lambda: os.close(0))
    run_case(darwin, output=FRAME[1:], option="b", input=FRAME + b"!")
    run_case(darwin, code=25, input=FRAME[:2])
    run_case(darwin, code=26, input=FRAME[:2] + b"X" + FRAME[3:])
    run_case(darwin, code=27, preexec_fn=lambda: os.close(0))

    # A live pipe with only two queued bytes guarantees positive short progress,
    # then returns would-block when the parser tries on the now-empty pipe.
    reader, writer = os.pipe()
    try:
        os.set_blocking(reader, False)
        assert os.write(writer, FRAME[:2]) == 2
        run_case(darwin, option="p", stdin=reader)
        run_case(darwin, code=24, stdin=reader)
    finally:
        os.close(writer)
        os.close(reader)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--verifier", type=Path, required=True, help="bootstrap compiler with caller receipt commands")
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    verifier = args.verifier.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="truss-reader-") as scratch:
        packages = prepare_packages(Path(scratch), verifier)
        images = {provider: build(compiler, package, args.replay) for provider, package in packages.items()}
        pin = replay_caller(verifier, packages, Path(scratch) / "parser.caller")
        check_native(images)
    print(f"reader frame parser passed native cases and source replay over three bindings ({pin})")


if __name__ == "__main__":
    main()
