"""Check the published number operations with independent Python integers."""

import argparse
import os
import random
import shutil
import subprocess
import tempfile
from pathlib import Path


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[2]
PINNED = TESTS / "pinned"
MAXIMUM = (1 << 64) - 1
SENTINEL = bytes([165])


def parse_reference(raw, radix):
    if not raw:
        return 1, 0
    allowed = b"0123456789" if radix == 10 else b"0123456789abcdefABCDEF"
    for index, byte in enumerate(raw):
        if byte not in allowed:
            return 2, index
        if int(raw[: index + 1], radix) > MAXIMUM:
            return 3, index
    return 0, int(raw, radix)


def cases():
    rng = random.Random(76489)
    for radix, op, spec in [(10, 0, "d"), (16, 1, "x")]:
        numbers = {0, 1, MAXIMUM, MAXIMUM - 1, 1 << 63}
        power = 1
        while power <= MAXIMUM:
            numbers.update(number for number in [power - 1, power, power + 1] if number <= MAXIMUM)
            power *= radix
        numbers.update(rng.getrandbits(64) for _ in range(128))
        for value in sorted(numbers):
            raw = format(value, spec).encode("ascii")
            for capacity in sorted({0, len(raw) - 1, len(raw), len(raw) + 1, 23}):
                written = raw if len(raw) <= capacity else b""
                request = bytes([op + 2, capacity]) + value.to_bytes(8, "big")
                expected = bytes([len(written)]) + SENTINEL * 2 + written + SENTINEL * (23 - len(written))
                yield (radix, value, capacity), request, expected
            for spelling in sorted({raw, raw.upper(), b"00" + raw}):
                request = bytes([op, len(spelling)]) + spelling
                expected = b"\0" + value.to_bytes(8, "big")
                yield (radix, spelling), request, expected

        samples = [
            b"", b"+0", b"-1", b" 1", b"1 ", b"1_0", b"0x1", b"0X1", b"1\x00",
            b"1\xff", b"9\xc3\xa9", b"0" * 255, b"0" * 254 + b"1",
            format(MAXIMUM + 1, spec).encode(), format(MAXIMUM + 1, spec).encode() + b"?",
            b"0" * 200 + format(MAXIMUM + 1, spec).encode() + b"1",
        ]
        samples.extend(bytes([byte]) for byte in range(256))
        alphabet = b"0123456789abcdefABCDEF?0\xff" if radix == 16 else b"0123456789?0\xff"
        samples += [
            bytes(rng.choice(alphabet) for _ in range(rng.randrange(0, 32))) for _ in range(128)
        ]
        for raw in samples:
            tag, payload = parse_reference(raw, radix)
            yield (radix, raw), bytes([op, len(raw)]) + raw, bytes([tag]) + payload.to_bytes(8, "big")


def decimal_prefix_cases():
    for case, request, _ in cases():
        if request[0] != 0:
            continue
        raw = request[2:]
        tag, payload = parse_reference(raw, 10)
        consumed = len(raw) if tag < 2 else payload
        value = int(raw[:consumed], 10) if consumed else 0
        expected = bytes([tag == 3]) + consumed.to_bytes(8, "big") + value.to_bytes(8, "big")
        yield case, request[1:], expected


def hexadecimal_exact_cases():
    for case, request, expected in cases():
        if request[0] == 1:
            yield case, request[1:], expected
    for raw in (
        b"0aF09", b"dEaDbEeF", b"00FfFfFfFfFfFfFfFf",
        b"Af:", b"dEAdG", b"a\xffF", b"0xFf", b"\x80aF",
        b"10000000000000000?", b"0" * 239 + b"FfFfFfFfFfFfFfFf",
    ):
        tag, payload = parse_reference(raw, 16)
        yield (16, raw), bytes([len(raw)]) + raw, bytes([tag]) + payload.to_bytes(8, "big")


def check(tool, package, env, corpus):
    lock = package / "package.lock"
    approved = lock.read_bytes()
    subprocess.run([tool, "lock", package], env=env, timeout=120, check=True)
    assert lock.read_bytes() == approved, "package lock differs from the approved fixture"
    subprocess.run([tool, "build", package], env=env, timeout=120, check=True)
    subprocess.run(
        [tool, "check", package, "--replay-only"], env=env, timeout=120, check=True
    )
    image = package / "build" / "aarch64-apple-darwin" / "numbers-test"
    inputs = b"".join(request for _, request, _ in corpus)
    output = subprocess.run([image], input=inputs, capture_output=True, env=env, timeout=10)
    assert output.returncode == 0, (tool, output.returncode, output.stderr)
    cursor = 0
    for case, _, expected in corpus:
        found = output.stdout[cursor : cursor + len(expected)]
        assert found == expected, (tool, case, found.hex(), expected.hex())
        cursor += len(expected)
    assert cursor == len(output.stdout), (tool, cursor, len(output.stdout))
    print(f"{tool}: {len(corpus)} number fixtures passed")
    return lock.read_bytes()


def prepare(package, staged, driver, extra_source):
    package.mkdir()
    for name in ("package.truss", "package.lock"):
        shutil.copyfile(PINNED / name, package / name)
    shutil.copyfile(driver, package / "main.truss")
    shutil.copyfile(extra_source, package / extra_source.name)
    shutil.copytree(staged / "packages", package / "packages")


def reject_source_mutation(tool, package, provider, before, after, env):
    approved = provider.read_text()
    assert approved.count(before) == 1
    lock = package / "package.lock"
    approved_lock = lock.read_bytes()
    try:
        provider.write_text(approved.replace(before, after))
        subprocess.run([tool, "lock", package], env=env, timeout=120, check=True)
        rejected = subprocess.run(
            [tool, "check", package], env=env, timeout=120, text=True, capture_output=True
        )
        assert rejected.returncode != 0 and "source verification failed" in rejected.stderr, rejected
        assert "budget" not in rejected.stderr, rejected
    finally:
        provider.write_text(approved)
        lock.write_bytes(approved_lock)


def check_decimal_proof(tool, package, canonical, env):
    provider = package / "packages/truss/encoding/numbers/inline/1.0.0/inline_numbers.truss"
    if canonical:
        changes = (
            ("scratch[at] = UInt8(48 + digit)", "scratch[at] = UInt8(if digit == 0 { 49 } else { 48 + digit })"),
            ("at == 20 or remaining > 0", "at >= 19 or remaining > 0"),
            ("output[0] = staged[start]", "output[0] = if start < 19 { 49 } else { staged[start] }"),
        )
    else:
        changes = (
            ("output[at] = UInt8(48 + digit)", "output[at] = UInt8(if before == 0 { 49 } else { 48 + digit })"),
            ("if value < 100 {", "if value <= 100 {"),
            ("if output.len < 2 { return 0 }", "if output.len <= 2 { return 0 }"),
        )
    for before, after in changes:
        reject_source_mutation(tool, package, provider, before, after, env)


def check_decimal_prefix_proof(tool, package, env):
    provider = package / "packages/truss/encoding/numbers/inline/1.0.0/inline_numbers.truss"
    for before, after in (
        ("let next = UInt64(byte - '0')", "let next = if byte == '0' { 1 } else { UInt64(byte - '0') }"),
        (
            "return DecimalPrefix { consumed: at, value: value, overflow: false }",
            "return DecimalPrefix { consumed: at + 1, value: value, overflow: false }",
        ),
        (
            "return DecimalPrefix { consumed: at, value: value, overflow: true }",
            "return DecimalPrefix { consumed: at, value: value, overflow: false }",
        ),
        (
            "if value > 1844674407370955161 or",
            "if value >= 1844674407370955161 or",
        ),
    ):
        reject_source_mutation(tool, package, provider, before, after, env)


def check_hexadecimal_proof(tool, package, env):
    provider = package / "packages/truss/encoding/numbers/inline/1.0.0/inline_numbers.truss"
    for before, after in (
        (
            "UInt64(byte - 'a') + 10",
            "if byte == 'a' { 11 } else { UInt64(byte - 'a') + 10 }",
        ),
        ("byte >= '0' and byte <= '9'", "byte >= '0' and byte <= ':'"),
        ("value = value * 16 + next", "value = value * 15 + next"),
    ):
        reject_source_mutation(tool, package, provider, before, after, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, nargs="+")
    parser.add_argument("--bootstrap", type=Path, help="fetch dependencies when using a raw self-hosted compiler")
    args = parser.parse_args()
    bootstrap = (args.bootstrap or args.compiler[0]).resolve(strict=True)
    corpus = list(cases())
    env = {**os.environ, "PATH": "/nonexistent"}
    with tempfile.TemporaryDirectory(prefix="truss-numbers-") as directory:
        root = Path(directory)
        staged = root / "staged"
        staged.mkdir()
        shutil.copyfile(PINNED / "package.truss", staged / "package.truss")
        subprocess.run(
            [bootstrap, "fetch", "--offline", "--target", "aarch64-apple-darwin", staged],
            check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=120,
        )
        for entry in ("legacy", "canonical"):
            locks = []
            for index, tool in enumerate(args.compiler):
                package = root / f"{entry}-{index}"
                prepare(package, staged, TESTS / "main.truss", TESTS / entry / "decimal.truss")
                tool = tool.resolve(strict=True)
                locks.append(check(tool, package, env, corpus))
                check_decimal_proof(tool, package, entry == "canonical", env)
            assert all(lock == locks[0] for lock in locks[1:]), f"package locks disagree for {entry}"

        prefix_corpus = list(decimal_prefix_cases())
        locks = []
        for index, tool in enumerate(args.compiler):
            package = root / f"prefix-{index}"
            prepare(package, staged, TESTS / "reference" / "prefix.truss",
                    TESTS / "prefix" / "driver.truss")
            tool = tool.resolve(strict=True)
            locks.append(check(tool, package, env, prefix_corpus))
            check_decimal_prefix_proof(tool, package, env)
        assert all(lock == locks[0] for lock in locks[1:]), "package locks disagree for prefix"

        hex_corpus = list(hexadecimal_exact_cases())
        locks = []
        for index, tool in enumerate(args.compiler):
            package = root / f"exact-hex-{index}"
            prepare(package, staged, TESTS / "reference" / "hex.truss",
                    TESTS / "hex" / "driver.truss")
            tool = tool.resolve(strict=True)
            locks.append(check(tool, package, env, hex_corpus))
            check_hexadecimal_proof(tool, package, env)
        assert all(lock == locks[0] for lock in locks[1:]), "package locks disagree for exact-hex"


if __name__ == "__main__":
    main()
