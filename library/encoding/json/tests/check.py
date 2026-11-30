"""Check JSON parsing and emission against a reference corpus."""

import argparse
import json
import os
import random
import shutil
import struct
import subprocess
import tempfile
from contextlib import nullcontext
from pathlib import Path


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[2]
COMPILER_PROOF_TIMEOUT_SECONDS = 900


def provider_source(package, capability):
    for line in (package / "package.lock").read_text().splitlines():
        fields = line.split()
        if fields[:2] == ["provider", capability]:
            source_name = Path(fields[2]).name.replace("-", "_") + ".truss"
            return Path("packages") / fields[2] / fields[3] / source_name
    raise AssertionError(f"fixture lock does not bind {capability}")


class ObjectPairs(tuple):
    pass


class NumberLexeme(str):
    pass


def reject_constant(value):
    raise ValueError(value)


def reference(raw):
    return json.loads(
        raw.decode("utf-8"),
        parse_int=NumberLexeme,
        parse_float=NumberLexeme,
        parse_constant=reject_constant,
        object_pairs_hook=ObjectPairs,
    )


def events(value):
    if isinstance(value, ObjectPairs):
        yield ("O", None)
        for key, member in value:
            yield ("K", key)
            yield from events(member)
        yield ("o", None)
    elif isinstance(value, list):
        yield ("A", None)
        for member in value:
            yield from events(member)
        yield ("a", None)
    elif isinstance(value, NumberLexeme):
        yield ("N", value)
    elif isinstance(value, str):
        yield ("S", value)
    elif isinstance(value, bool):
        yield ("B", value)
    else:
        assert value is None
        yield ("Z", None)


def decode_events(transcript, raw):
    at = 3
    previous = 0
    while at < len(transcript):
        label = chr(transcript[at])
        start, end = struct.unpack_from(">HH", transcript, at + 1)
        assert previous <= start < end <= len(raw)
        assert all(byte in b" \r\n\t,:" for byte in raw[previous:start])
        token = raw[start:end]
        previous = end
        at += 5
        if label in "KS":
            chars = []
            while True:
                scalar = struct.unpack_from(">I", transcript, at)[0]
                at += 4
                if scalar == 0xFFFFFFFF:
                    break
                chars.append(chr(scalar))
            decoded = "".join(chars)
            assert decoded == reference(token), (decoded, token)
            yield (label, decoded)
        elif label == "N":
            yield (label, token.decode("ascii"))
        elif label == "B":
            assert token in (b"true", b"false")
            yield (label, token == b"true")
        else:
            assert token == {"O": b"{", "o": b"}", "A": b"[", "a": b"]", "Z": b"null"}[label]
            yield (label, None)
    assert all(byte in b" \r\n\t" for byte in raw[previous:])


def generate_case(randomizer, depth):
    kind = randomizer.randrange(6 if depth else 4)
    if kind == 0:
        return randomizer.choice([None, True, False])
    if kind == 1:
        return randomizer.randrange(-(10**60), 10**60)
    if kind == 2:
        return randomizer.randrange(-1000, 1000) / 128
    if kind == 3:
        return "".join(randomizer.choices(list('a"\\/\x00\n\té世界😀\U0010FFFF'), k=randomizer.randrange(8)))
    if kind == 4:
        return [generate_case(randomizer, depth - 1) for _ in range(randomizer.randrange(4))]
    return {str(index): generate_case(randomizer, depth - 1) for index in range(randomizer.randrange(4))}


def corpus():
    for raw in (
        b"\r\n null\t",
        b"true",
        b"false",
        b'"\\uD800\\uDC00\\uDBFF\\uDFFF\\u00aF"',
        b'"\\b\\f\\n\\r\\t\\/\\\\\\"\\u0000\\u001f"',
        b'[ "\\uD800\\uDC00", {"a\\"b": "c\\"d"}, 0 ]',
        '{"": ["世界", "😀", "é"], "duplicate": 1, "duplicate": true}'.encode(),
        b'{"n": [-0, 0.012, 100, 1.000e+00, -1234E-012, 1e999999999999999999999999999999999]}',
        b"9" + b"0" * 2800,
        b"{}",
        b"[[], {}, [true, null]]",
        b' [{"first": [], "second": [false, null], "third": {"x": true}}] ',
    ):
        yield raw, 64, b"V"
    for raw in (
        b"",
        b"\t \r",
        b"\xef\xbb\xbf{}",
        b"truefalse",
        b"tRue",
        b"1 2",
        b"01",
        b"-01",
        b"+1",
        b"-",
        b"1.",
        b"1e",
        b"1E+",
        b"NaN",
        b"Infinity",
        b".1",
        b"0xFF",
        b"[,1]",
        b"[1,]",
        b"[1,,2]",
        b"[1 2]",
        b"[}",
        b"[",
        b"[1",
        b'{"a"}',
        b'{"a":1,}',
        b'{"a":}',
        b'{"a":1 "b":2}',
        b'{a:1}',
        b'{":": [',
        b'"bad\\x"',
        b'"bad\\U0000"',
        b'"bad\\u00AX"',
        b'"bad\\u125"',
        b'"bad\\uD800"',
        b'"bad\\uDF00"',
        b'"bad\\uD800\\u0050"',
        b'"bad\\uD800\\uD800"',
        b'"bad\\uD800\\\\uDC00"',
        b'"bad\x00"',
        b'"bad\n"',
        b'"bad\x1f"',
        b'"\xf0\x9f\x98"',
        b'"\xc0\xaf"',
        b'"\xed\xa0\x80"',
        b'"\xf4\x90\x80\x80"',
        b'"not finished',
        b'"end\\"',
    ):
        yield raw, 64, b"I"
    yield b"true", 0, b"V"
    yield b"[]", 0, b"D"
    yield b"[[]]", 1, b"D"
    yield b'{"x":{"y":[]}}', 2, b"D"
    yield b"[" * 64 + b"{}" + b"]" * 64, 64, b"D"
    yield b"[" * 64 + b"0" + b"]" * 64, 64, b"V"
    randomizer = random.Random(8259)
    for index in range(64):
        value = generate_case(randomizer, 5)
        raw = json.dumps(value, ensure_ascii=index % 2 == 0, separators=(",", ":")).encode()
        yield raw, 64, b"V"
        yield raw + b"]", 64, b"I"


def write_scalar(image, env, scalar, capacity):
    supplied = bytes([255, capacity]) + scalar.to_bytes(4, "big")
    result = subprocess.run(
        [image, "fixture-input"], input=supplied, capture_output=True, env=env, timeout=5, check=True,
    )
    return result.stdout


def check_scalar_writes(image, env):
    for scalar in (0, 9, 15, 16, 26, 31, 32, 34, 92, 127, 128, 2047, 2048,
                   4095, 4096, 55295, 55296, 57343, 57344, 65535, 65536,
                   262143, 262144, 1048575, 1048576, 1114111, 1114112, 4294967295):
        if scalar > 1114111 or 55296 <= scalar <= 57343:
            encoded = b""
        elif scalar < 32:
            encoded = f"\\u{scalar:04x}".encode()
        elif scalar in (34, 92):
            encoded = bytes([92, scalar])
        else:
            encoded = chr(scalar).encode()
        for capacity in range(7):
            written = encoded if len(encoded) <= capacity else b""
            expected = bytes([len(written), 165]) + written + bytes([165] * (7 - len(written)))
            assert write_scalar(image, env, scalar, capacity) == expected, (scalar, capacity)


def check_compiler(tool, package, env, approved_lock, verify_escapes=False):
    subprocess.run([tool, "lock", package], check=True, env=env, timeout=120)
    assert (package / "package.lock").read_bytes() == approved_lock, "package lock differs from the approved fixture"
    subprocess.run([tool, "build", package], check=True, env=env,
                   timeout=COMPILER_PROOF_TIMEOUT_SECONDS)
    subprocess.run(
        [tool, "check", package, "--replay-only"], check=True, env=env,
        timeout=COMPILER_PROOF_TIMEOUT_SECONDS,
    )
    image = package / "build" / "aarch64-apple-darwin" / "json-test"
    subprocess.run([image], check=True, env=env, timeout=5)
    check_scalar_writes(image, env)
    count = 0
    for raw, depth, expected in corpus():
        command_input = bytes([depth]) + len(raw).to_bytes(2, "big") + raw
        result = subprocess.run([image, "fixture-input"], input=command_input, capture_output=True, env=env, timeout=5)
        try:
            assert result.returncode == 0, (result.returncode, result.stderr)
            assert result.stdout[:1] == expected, result.stdout[:3]
            offset = struct.unpack_from(">H", result.stdout, 1)[0]
            assert offset <= len(raw)
            if expected == b"V":
                assert offset == len(raw)
                decoded = list(decode_events(result.stdout, raw))
                assert decoded == list(events(reference(raw))), decoded
            else:
                assert len(result.stdout) == 3
                if expected == b"D":
                    assert raw[offset:offset + 1] in (b"[", b"{")
        except (AssertionError, ValueError, struct.error) as error:
            raise AssertionError((tool, expected, depth, raw, error)) from error
        count += 1
    if verify_escapes:
        check_escape_mutations(tool, package, env, approved_lock)
    (image.parent / ".proof-cache").unlink()
    print(f"{tool}: {count} JSON fixtures passed")


def check_number_mutation(verifier, tools, package, env):
    path = provider_source(package, "Json")
    provider = package / path
    source = provider.read_text()
    guard = "if first == '0' {"
    assert source.count(guard) == 1
    provider.write_text(source.replace(guard, "if first == '9' {"))
    lock = [verifier, "lock", package]
    try:
        subprocess.run(lock, check=True, env=env, timeout=120)
        for tool in tools:
            rejected = subprocess.run(
                [tool, "check", package, "--diagnostic-format=json"],
                capture_output=True, env=env, timeout=COMPILER_PROOF_TIMEOUT_SECONDS,
            )
            check_mutation_rejection(rejected, path, assertion=True)
    finally:
        provider.write_text(source)
        subprocess.run(lock, check=True, env=env, timeout=120)


def check_escape_mutations(tool, package, env, approved_lock):
    path = provider_source(package, "Json")
    provider = package / path
    source = provider.read_text()
    lock = [tool, "lock", package]
    check = [tool, "check", package, "--diagnostic-format=json"]
    for before, after in (
        ("if low < 56320 or low > 57343 { return INVALID_SCALAR }",
         "if low <= 56320 or low > 57343 { return INVALID_SCALAR }"),
        ("(high - 55296) * 1024", "(high - 55296) * 1023"),
        ("else { if byte >= 'A' and byte <= 'F' { UInt32(byte) - 55 }",
         "else { if byte >= 'A' and byte <= 'F' { UInt32(byte) - 54 }"),
        ("input[at + 7] != 'u'", "input[at + 7] != 'v'"),
        ("let next = at + 12", "let next = at + 11"),
        ("if second == 't' { return JsonScalar { valid: true, next: offset + 2, scalar: 9 } }",
         "if second == 't' { return JsonScalar { valid: true, next: offset + 2, scalar: 10 } }"),
    ):
        assert source.count(before) == 1, before
        try:
            provider.write_text(source.replace(before, after))
            subprocess.run(lock, check=True, env=env, timeout=120)
            fresh = subprocess.run(check, capture_output=True, env=env, timeout=COMPILER_PROOF_TIMEOUT_SECONDS)
            check_mutation_rejection(fresh, path, assertion=True)
            replay = subprocess.run([*check, "--replay-only"], capture_output=True, env=env,
                                    timeout=COMPILER_PROOF_TIMEOUT_SECONDS)
            assert replay.returncode != 0, (tool, before, replay)
            diagnostic = json.loads(replay.stderr)
            assert diagnostic["code"] in ("proof.stale-evidence", "proof.unestablished",
                                          "proof.postcondition", "proof.assertion"), diagnostic
        finally:
            provider.write_text(source)
            (package / "package.lock").write_bytes(approved_lock)


def check_cursor_mutation(verifier, tools, package, image, env):
    path = provider_source(package, "Json")
    provider = package / path
    source = provider.read_text()
    completed_member = "if frame == OBJECT_VALUE { return OBJECT_NEXT }"
    assert source.count(completed_member) == 1
    provider.write_text(source.replace(
        completed_member, "if frame == OBJECT_VALUE { return OBJECT_VALUE }",
    ))
    lock = [verifier, "lock", package]
    try:
        subprocess.run(lock, check=True, env=env, timeout=120)
        raw = b'[{"a": [], "b": true}]'
        supplied = bytes([4]) + len(raw).to_bytes(2, "big") + raw
        for tool in tools:
            built = subprocess.run([tool, "build", package, "--diagnostic-format=json"],
                                   capture_output=True, env=env, timeout=COMPILER_PROOF_TIMEOUT_SECONDS)
            if built.returncode != 0:
                check_mutation_rejection(built, path, assertion=True)
                continue
            subprocess.run(
                [tool, "check", package, "--replay-only"],
                check=True, env=env, timeout=COMPILER_PROOF_TIMEOUT_SECONDS,
            )
            result = subprocess.run(
                [image, "fixture-input"], input=supplied, capture_output=True, env=env, timeout=5, check=True,
            )
            assert result.stdout == b"I" + raw.index(b",").to_bytes(2, "big"), (tool, result)
    finally:
        provider.write_text(source)
        subprocess.run(lock, check=True, env=env, timeout=120)


def check_writer_mutation(verifier, tools, package, env):
    path = provider_source(package, "Json")
    provider = package / path
    source = provider.read_text()
    store = "output[2] = '0'"
    assert source.count(store) == 1
    provider.write_text(source.replace(store, "output[2] = '1'"))
    lock = [verifier, "lock", package]
    try:
        subprocess.run(lock, check=True, env=env, timeout=120)
        for tool in tools:
            rejected = subprocess.run(
                [tool, "check", package, "--diagnostic-format=json"],
                capture_output=True, env=env, timeout=COMPILER_PROOF_TIMEOUT_SECONDS,
            )
            check_mutation_rejection(rejected, path)
    finally:
        provider.write_text(source)
        subprocess.run(lock, check=True, env=env, timeout=120)


def check_mutation_rejection(rejected, path, assertion=False):
    assert rejected.returncode != 0, rejected
    diagnostic = json.loads(rejected.stderr)
    codes = ("proof.postcondition", "proof.unestablished")
    if assertion:
        codes += ("proof.assertion",)
    assert diagnostic["code"] in codes, diagnostic
    primary = diagnostic["primary"]
    if primary and primary["file"] != path.as_posix():
        # A public contract names its failed clause first and the provider return second.
        assert diagnostic["code"] == "proof.postcondition", diagnostic
        assert any(related["file"] == path.as_posix() for related in diagnostic["related"]), diagnostic


def check_scalar_proof(tools, bootstrap, env):
    with tempfile.TemporaryDirectory(prefix="truss-json-scalar-proof-") as scratch:
        package = Path(scratch)
        for name in ("package.truss", "package.lock", "main.truss"):
            shutil.copyfile(TESTS / "scalar-proof" / name, package / name)
        approved_lock = (package / "package.lock").read_bytes()
        subprocess.run(
            [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", package],
            check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=120,
        )
        image = package / "build" / "aarch64-apple-darwin" / "json-scalar-proof"
        for tool in tools:
            run = [tool, "lock", package]
            subprocess.run(run, check=True, env=env, timeout=120)
            assert (package / "package.lock").read_bytes() == approved_lock
            subprocess.run([tool, "build", package], check=True, env=env,
                           timeout=COMPILER_PROOF_TIMEOUT_SECONDS)
            subprocess.run([tool, "check", package, "--replay-only"], check=True, env=env,
                           timeout=COMPILER_PROOF_TIMEOUT_SECONDS)
            subprocess.run([image], check=True, env=env, timeout=5)
            (image.parent / ".proof-cache").unlink()
            for path, before, after in (
                (provider_source(package, "Json"), "next: offset + 1, scalar: UInt32(content[offset])",
                 "next: offset + 1, scalar: UInt32(content[offset]) + 1"),
                (provider_source(package, "Json"), "end: at + 1, closing: false", "end: at, closing: false"),
                (provider_source(package, "Utf8"), "output[0] = UInt8(192 + high)", "output[0] = UInt8(191 + high)"),
            ):
                provider = package / path
                source = provider.read_text()
                assert source.count(before) == 1
                try:
                    provider.write_text(source.replace(before, after))
                    subprocess.run(run, check=True, env=env, timeout=120)
                    rejected = subprocess.run(
                        [tool, "check", package, "--diagnostic-format=json"],
                        capture_output=True, env=env, timeout=COMPILER_PROOF_TIMEOUT_SECONDS,
                    )
                    check_mutation_rejection(rejected, path)
                finally:
                    provider.write_text(source)
                    (package / "package.lock").write_bytes(approved_lock)
    print("JSON scalar roundtrip and exact delimiter mutations passed on both compilers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, nargs="+")
    parser.add_argument("--verifier", type=Path, help="check linked digits and exercise provider mutations")
    parser.add_argument("--bootstrap", type=Path, help="fetch dependencies when using a raw self-hosted compiler")
    parser.add_argument("--output-directory", type=Path, help="retain the approved source package in a new directory")
    args = parser.parse_args()
    tools = [tool.resolve(strict=True) for tool in args.compiler]
    env = {**os.environ, "PATH": "/nonexistent"}
    bootstrap = (args.bootstrap or args.verifier or tools[0]).resolve(strict=True)
    workspace = (nullcontext(args.output_directory) if args.output_directory
                 else tempfile.TemporaryDirectory(prefix="truss-json-"))
    with workspace as directory:
        package = Path(directory)
        if args.output_directory:
            package.mkdir()
        for name in ("package.truss", "package.lock", "main.truss"):
            shutil.copyfile(TESTS / name, package / name)
        approved_lock = (TESTS / "package.lock").read_bytes()
        subprocess.run(
            [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", package],
            check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=120,
        )
        for tool in tools:
            check_compiler(tool, package, env, approved_lock, verify_escapes=args.verifier is not None)
        if args.verifier:
            verifier = args.verifier.resolve(strict=True)
            image = package / "build" / "aarch64-apple-darwin" / "json-test"
            for leaf in ("is_digit", "hex_digit"):
                subprocess.run(
                    [verifier, "verify", package, "--image", image, "--function", leaf],
                    check=True,
                    env=env,
                    timeout=120,
                )
            check_cursor_mutation(verifier, tools, package, image, env)
            check_number_mutation(verifier, tools, package, env)
            check_writer_mutation(verifier, tools, package, env)
        if args.output_directory:
            assert (package / "package.lock").read_bytes() == approved_lock
            shutil.rmtree(package / "build")
    check_scalar_proof(tools, bootstrap, env)


if __name__ == "__main__":
    main()
