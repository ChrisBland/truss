"""Compare the published SHA-256 package with independent digest and workspace witnesses."""

import argparse
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[2]
MODEL = LIBRARY.parent / "verification" / "sha256-stream.model"
MAX_BYTES = (1 << 61) - 1
PAYLOAD_LENGTHS = (0, 1, 3, 55, 56, 63, 64, 65, 119, 120, 127, 128, 129, 257)
MANIFEST = '''package "sha256-test" {
    requires Sha256 from "truss/crypto/sha256" version "1.0.0"
    bind Sha256 to provider "truss/crypto/sha256/inline" version "1.0.0"
}
'''
OFFLINE = {**os.environ, "PATH": "/nonexistent"}


def byte_array(data):
    return "[" + ", ".join(str(byte) for byte in data) + "]"


def byte_argument(data):
    return "&" + byte_array(data) if data else '&""'


def workspace_witnesses():
    def decode(field):
        return b"" if field == "-" else bytes.fromhex(field)

    version, *rows = MODEL.read_text().splitlines()
    assert version == "truss-sha256-stream-v1"
    for row in rows:
        name, split, mask, raw, seed, first, last = row.split()
        split, mask = int(split), int(mask)
        raw, seed, first, last = map(decode, (raw, seed, first, last))
        assert 0 <= split <= len(raw) and len(seed) in (0, 104), name
        assert 0 <= mask <= 3, name
        total = int.from_bytes(seed[:8], "big")
        pending = seed[40:40 + total % 64]
        for index, (chunk, expected) in enumerate(((raw[:split], first), (raw[split:], last))):
            admitted = total + len(chunk) <= MAX_BYTES
            assert bool(mask & (1 << index)) == admitted, name
            if admitted:
                total += len(chunk)
                rolling = pending + chunk
                pending = rolling[len(rolling) - total % 64:]
            assert len(expected) == 72 + len(pending), name
            assert int.from_bytes(expected[:8], "big") == total and expected[40:-32] == pending, name
        if not seed:
            assert first[-32:] == hashlib.sha256(raw[:split]).digest(), name
            assert last[-32:] == hashlib.sha256(raw).digest(), name
        yield name, seed, raw, split, mask, first, last


def generate_main():
    data = bytes((index * 137 + 208) % 256 for index in range(max(PAYLOAD_LENGTHS)))
    abc_digest = byte_array(hashlib.sha256(b"abc").digest())
    lines = [
        "function main() -> UInt8 imports Hash = Sha256 {",
        "    if Hash.workspace_size() != 104 { return 1 }",
        "    if preserves_on_failure() == false { return 2 }",
        f'    if matches_every_split(&"abc", &{abc_digest}) == false {{ return 3 }}',
        f"    let data: [UInt8; {len(data)}] = {byte_array(data)}",
    ]
    expectations = {1: "workspace size", 2: "atomic failure", 3: "abc reference digest"}
    for error, length in enumerate(PAYLOAD_LENGTHS, 4):
        expected = byte_array(hashlib.sha256(data[:length]).digest())
        lines.append(
            f"    if matches_every_split(&data[0..{length}], &{expected}) == false {{ return {error} }}"
        )
        expectations[error] = f"every split of {length} bytes"
    error = len(expectations) + 1
    expected = byte_array(hashlib.sha256(data).digest())
    lines.append(f"    if matches_byte_updates(&data, &{expected}) == false {{ return {error} }}")
    expectations[error] = "byte-at-a-time updates"
    error += 1
    expected = byte_array(hashlib.sha256(b"a" * 1_000_000).digest())
    lines.append(f"    if matches_million_bytes(&{expected}) == false {{ return {error} }}")
    expectations[error] = "one million bytes"
    for name, seed, raw, split, mask, first, last in workspace_witnesses():
        error += 1
        lines.append(
            f"    if matches_workspace_witness({byte_argument(seed)}, {byte_argument(raw)}, {split}, {mask}, "
            f"{byte_argument(first)}, {byte_argument(last)}) == false {{ return {error} }}"
        )
        expectations[error] = f"workspace and digest witness {name}"
    lines += ["    0", "}", ""]
    return "\n".join(lines), expectations


def run(tool, action, package, *options, **kwargs):
    return subprocess.run([tool, action, package, *options],
                          env=OFFLINE, timeout=120, **kwargs)


def check_rounds(verifier, package):
    run(verifier, "verify-core", package, "--sha256-rounds", check=True)
    provider = package / "packages/truss/crypto/sha256/inline/1.0.0/inline_sha256.truss"
    source = provider.read_bytes()
    approved = b"1116352408, 1899447441"
    assert source.count(approved) == 1
    provider.write_bytes(source.replace(approved, b"1116352409, 1899447441"))
    run(verifier, "lock", package, check=True)
    rejected = run(verifier, "verify-core", package, "--sha256-rounds",
                   capture_output=True, text=True)
    assert rejected.returncode != 0, rejected.stdout
    assert "typed round loop differs" in rejected.stderr, rejected.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, nargs="+")
    parser.add_argument("--verifier", type=Path, help="check the typed round loop")
    parser.add_argument("--bootstrap", type=Path, help="fetch dependencies when using a raw self-hosted compiler")
    args = parser.parse_args()
    tools = [tool.resolve(strict=True) for tool in args.compiler]
    bootstrap = (args.bootstrap or args.verifier or tools[0]).resolve(strict=True)
    source, expectations = generate_main()
    with tempfile.TemporaryDirectory(prefix="truss-sha256-") as directory:
        package = Path(directory)
        (package / "package.truss").write_text(MANIFEST)
        (package / "main.truss").write_text((TESTS / "main.truss").read_text() + "\n" + source)
        subprocess.run(
            [bootstrap, "fetch", "--offline", "--target", "aarch64-apple-darwin", package],
            check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=120,
        )
        approved_lock = None
        image = package / "build/aarch64-apple-darwin/sha256-test"
        for tool in tools:
            run(tool, "lock", package, check=True)
            lock = (package / "package.lock").read_bytes()
            if approved_lock is None:
                approved_lock = lock
            assert lock == approved_lock, "The compilers produced different package locks"
            run(tool, "build", package, check=True)
            run(tool, "check", package, "--replay-only", check=True)
            result = subprocess.run([image], env=OFFLINE, timeout=120)
            if result.returncode:
                detail = expectations.get(result.returncode, "native execution")
                raise SystemExit(f"{tool}: {detail} failed with status {result.returncode}")
            (image.parent / ".proof-cache").unlink()
            print(f"{tool}: all digest checks passed", flush=True)
        if args.verifier:
            verifier = args.verifier.resolve(strict=True)
            check_rounds(verifier, package)


if __name__ == "__main__":
    main()
