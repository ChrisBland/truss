#!/usr/bin/env python3
"""Build and compare directory manifests with the independent Python model."""

import argparse
import errno
import hashlib
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile


APP = Path(__file__).resolve().parents[1]
ROOT = APP.parents[1]
TARGET = "aarch64-apple-darwin"
HEADER = b"truss-directory-manifest-v1\n"


def run(command, **kwargs):
    return subprocess.run(command, timeout=180, check=True, **kwargs)


def build(compiler, source, destination, name, bootstrap):
    destination.mkdir()
    for path in source.glob("*.truss"):
        shutil.copyfile(path, destination / path.name)
    lock = source / "package.lock"
    subprocess.run(
        [bootstrap, "fetch", "--offline", "--target", "aarch64-apple-darwin", destination],
        check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(ROOT)}, timeout=180,
    )
    environment = {**os.environ, "PATH": "/nonexistent"}
    run([compiler, "lock", destination], env=environment)
    if lock.exists():
        assert lock.read_bytes() == (destination / "package.lock").read_bytes(), name
    run([compiler, "build", destination], env=environment)
    run([compiler, "check", destination, "--replay-only"], env=environment)
    return destination / "build" / TARGET / name


def write(root, relative, data):
    full = root + b"/" + relative
    os.makedirs(os.path.dirname(full), exist_ok=True)
    with open(full, "wb") as output:
        output.write(data)


def reference(root):
    result = {}
    for directory, _, names in os.walk(root, followlinks=False):
        for name in names:
            full = directory + b"/" + name
            if stat.S_ISREG(os.stat(full, follow_symlinks=False).st_mode):
                with open(full, "rb") as source:
                    result[os.path.relpath(full, root)] = hashlib.sha256(source.read()).hexdigest().encode()
    return result


def encode(data):
    return HEADER + b"".join(key.hex().encode() + b"\t" + data[key] + b"\n" for key in sorted(data))


def expected_diff(before, after):
    lines = []
    for key in sorted(before.keys() | after.keys()):
        if key not in before:
            change = b"added"
        elif key not in after:
            change = b"removed"
        elif before[key] != after[key]:
            change = b"changed"
        else:
            continue
        lines.append(change + b"\t" + key.hex().encode() + b"\n")
    return b"".join(lines)


def check(executable, workspace):
    tree = workspace / ("deep-" + "a" * 84) / ("deep-" + "b" * 84) / ("deep-" + "c" * 84)
    tree.mkdir(parents=True)
    root = os.fsencode(tree)

    def call(*args, status=0):
        result = subprocess.run([executable, *args], capture_output=True, timeout=60)
        assert result.returncode == status, (args, result.returncode, result.stderr)
        return result.stdout

    assert call("scan", tree) == HEADER
    write(root, b"large.bin", bytes(range(256)) * 8193)
    write(root, b"empty", b"")
    write(root, b"nested/deeper/line\nbreak\tname", b"embedded \0 byte in file")
    write(root, b"nested/prefix-1", b"first")
    write(root, b"nested/prefix-10", b"second")
    write(root, b"space & quote ' name", b"text\n")
    try:
        write(root, b"raw-\xff-name", b"raw path")
    except OSError as error:
        if error.errno not in (errno.EILSEQ, errno.EINVAL, errno.EPERM):
            raise
    for index in range(80):
        write(root, f"rows/{index:03}-".encode() + b"p" * 75, bytes([index]))
    os.symlink(b"large.bin", root + b"/skipped-file-link")
    os.symlink(b"nested", root + b"/skipped-directory-link")
    os.mkfifo(root + b"/skipped-pipe")
    assert call("scan", tree / "skipped-directory-link", status=3) == b""

    before = reference(root)
    first = workspace / "before.manifest"
    first.write_bytes(call("scan", tree))
    assert first.read_bytes() == encode(before)
    assert call("scan", os.fsencode(tree) + b"/") == first.read_bytes()
    write(root, b"large.bin", b"new")
    write(root, b"nested/deeper/added\nfile", b"new file")
    os.unlink(root + b"/nested/prefix-1")
    after = reference(root)
    second = workspace / "after.manifest"
    second.write_bytes(call("scan", tree))
    assert second.read_bytes() == encode(after)
    assert call("diff", first, second) == expected_diff(before, after)
    assert call("diff", second, first) == expected_diff(after, before)
    assert call("diff", second, second) == b""

    raw = workspace / "raw.manifest"
    raw.write_bytes(encode({b"\xff\n\t": b"0" * 64}))
    zero = workspace / "zero.manifest"
    zero.write_bytes(HEADER)
    assert call("diff", zero, raw) == b"added\tff0a09\n"

    bad = workspace / "bad.manifest"
    good_line = b"61\t" + b"a" * 64 + b"\n"
    for malformed in [
        b"wrong-header\n", HEADER + good_line[:-1], HEADER + good_line * 2,
        HEADER + b"62\t" + b"a" * 64 + b"\n" + good_line,
        HEADER + b"6A\t" + b"a" * 64 + b"\n", HEADER + b"00\t" + b"a" * 64 + b"\n",
        HEADER + b"2e2e\t" + b"a" * 64 + b"\n", HEADER + b"61\t" + b"g" * 64 + b"\n",
    ]:
        bad.write_bytes(malformed)
        assert call("diff", second, bad, status=2) == b""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("--self-hosted", type=Path)
    options = parser.parse_args()
    c0 = options.bootstrap.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="truss-manifest-") as temporary:
        workspace = Path(temporary)
        c1 = options.self_hosted or build(c0, ROOT / "compiler", workspace / "compiler", "truss-compiler", c0)
        for name, compiler in [("bootstrap", c0), ("self-hosted", c1.resolve(strict=True))]:
            image = build(compiler, APP, workspace / f"{name}-package", "directory-manifest", c0)
            case = workspace / name
            case.mkdir()
            check(image, case)
            print(f"Manifest build, proof replay, and reference checks passed for {name}.")


if __name__ == "__main__":
    main()
