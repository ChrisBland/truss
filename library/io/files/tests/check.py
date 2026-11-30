"""Exercise Files write reports under host descriptor faults, limits, and source mutations."""

import argparse
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[2]
PAYLOAD = b"A\0BCDE!"
PROVIDER = Path("packages/truss/io/files/local/1.0.0/macos/darwin_files.truss")
TARGET = "aarch64-apple-darwin"

SCRIPTED_WRITE = """
        // The test supplies one command per attempt on stdin.
        if descriptor == 1 {
            let mutable script: [UInt8; 1] = [0]
            if host_read(0, &mutable script) == 1 {
                if script[0] == 'I' { return Interrupted }
                if script[0] == 'Z' { return Progress(0) }
                if script[0] == 'S' and input.len - at > 2 {
                    return transfer_status(host_write(descriptor, &input[at..at + 2]), input.len - at)
                }
            }
        }
"""


def replace_once(source, before, after):
    assert source.count(before) == 1, before
    return source.replace(before, after)


def run(compiler, command, package, *options, **kwargs):
    return subprocess.run(
        [compiler, command, package, *options],
        env={**os.environ, "PATH": "/nonexistent"}, timeout=45, **kwargs,
    )


def build(compiler, package):
    run(compiler, "build", package, check=True)
    run(compiler, "check", package, "--replay-only", check=True)
    return package / "build" / TARGET / "files-write-count-tests"


def native(image, data, directory, status, output=b"", error=b"", **options):
    result = subprocess.run(
        [image], input=data, cwd=directory, timeout=5,
        stdout=options.pop("stdout", subprocess.PIPE), stderr=subprocess.PIPE, **options,
    )
    assert (result.returncode, result.stdout, result.stderr) == (status, output, error), (data, result)


def limited(extent):
    def configure():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (extent, extent))

    return configure


def check_darwin(image, directory):
    native(image, b"c", directory, 23, PAYLOAD)
    native(image, b"e", directory, 23, error=PAYLOAD)
    native(image, b"l", directory, 0, PAYLOAD)
    native(image, b"c", directory, 32, preexec_fn=lambda: os.close(1))
    native(image, b"l", directory, 2, preexec_fn=lambda: os.close(1))
    native(image, b"z", directory, 16, preexec_fn=lambda: os.close(1))

    for extent in (1, 3, 6):
        with tempfile.TemporaryFile() as output:
            native(image, b"c", directory, 32 + extent, None, stdout=output, preexec_fn=limited(extent))
            output.seek(0)
            assert output.read() == PAYLOAD[:extent], extent

    target = directory / "file-output"
    native(image, b"f", directory, 35, preexec_fn=limited(3))
    assert target.read_bytes() == PAYLOAD[:3]


def stage_files(package, staged_store):
    store = package / "packages" / "truss"
    for coordinate, source in (
        ("io/files/1.0.0", "io/files"),
        ("io/files/local/1.0.0", "io/files/local"),
        ("memory/bytes/1.0.0", "memory/bytes"),
        ("memory/bytes/inline/1.0.0", "memory/bytes/inline"),
    ):
        release = staged_store / "truss" / coordinate if staged_store else LIBRARY / source
        shutil.copytree(release, store / coordinate)


def check_compiler(compiler, staged_store):
    with tempfile.TemporaryDirectory(prefix="truss-write-count-") as folder:
        package = Path(folder)
        for name in ("main.truss", "package.truss", "package.lock"):
            shutil.copyfile(TESTS / name, package / name)
        stage_files(package, staged_store)
        expected = (package / "package.lock").read_bytes()
        run(compiler, "lock", package, check=True)
        assert (package / "package.lock").read_bytes() == expected
        check_darwin(build(compiler, package), package)

        provider = package / PROVIDER
        original = provider.read_text()
        first_attempt = "        if at == input.len { return Progress(0) }\n"
        provider.write_text(replace_once(original, first_attempt, first_attempt + SCRIPTED_WRITE))
        run(compiler, "lock", package, check=True)
        scripted = build(compiler, package)
        native(scripted, b"cISI", package, 23, PAYLOAD)
        native(scripted, b"cSIZ", package, 34, PAYLOAD[:2])
        native(scripted, b"cIZ", package, 32)

        progress = "        if count > capacity { return Failed(INVALID_STATUS) }\n        Progress(count)"
        mutations = [
            ("let next = at + count", "let next = at + 1", ("assert",)),
            (progress, progress.replace("Progress(count)", "Progress(0)"), ("postcondition", "proof obligation")),
        ]
        for before, after, diagnostics in mutations:
            provider.write_text(replace_once(original, before, after))
            run(compiler, "lock", package, check=True)
            rejected = run(compiler, "check", package, capture_output=True, text=True)
            assert rejected.returncode != 0 and any(text in rejected.stderr for text in diagnostics), (
                before, rejected.stderr,
            )

    print(f"{compiler.name} passed Files write reports, short writes, interruptions, and proof mutations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compilers", nargs="+", type=Path)
    parser.add_argument("--staged-store", type=Path)
    args = parser.parse_args()
    for compiler in args.compilers:
        check_compiler(compiler.resolve(), args.staged_store)


if __name__ == "__main__":
    main()
