#!/usr/bin/env python3
"""Check typed TLS server context preparation with a disposable Darwin keychain."""

import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import runpy
import secrets
import shutil
import subprocess
import tempfile


TESTS = Path(__file__).resolve().parent
LIBRARY = TESTS.parents[2]
HOST_PREMISES = (
    "CoreFoundation.CFDataCreate.copied-span",
    "CoreFoundation.CFArrayCreate.borrowed-identity",
    "CoreFoundation.CFRelease.owned-object",
    "Security.SecCertificateCreateWithData.der",
    "Security.SecKeychainOpen.explicit-path",
    "Security.SecIdentityCreateWithCertificate.keychain-identity",
    "Security.SSLCreateContext.server-stream",
    "Security.SSLSetProtocolVersionMin.tls12",
    "Security.SSLSetCertificate.local-identity",
)


def build(compiler, verifier, bootstrap, package, fixtures=TESTS, name="tls-server-context-test", premises=HOST_PREMISES):
    package.mkdir()
    for filename in ("main.truss", "package.truss", "package.lock"):
        shutil.copyfile(fixtures / filename, package / filename)
    subprocess.run(
        [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", package],
        check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=180,
    )
    lock = package / "package.lock"
    expected = lock.read_bytes()
    env = {**os.environ, "PATH": "/nonexistent"}
    subprocess.run([compiler, "lock", package], check=True, env=env, timeout=90)
    assert lock.read_bytes() == expected, "TLS server fixture package pins changed"
    subprocess.run([compiler, "build", package], check=True, env=env, timeout=90)
    subprocess.run([compiler, "check", package, "--replay-only"], check=True, env=env, timeout=90)
    binary = package / "build/aarch64-apple-darwin" / name
    if verifier:
        report = subprocess.run([verifier, "verify", package, "--image", binary, "--host"],
                                check=True, capture_output=True, text=True, env=env, timeout=90).stdout
        for premise in premises:
            assert f"assumption darwin.{premise}.v1" in report, report
    print(f"{name} build and artifact replay passed")
    return binary


def checked(executable, operation, *arguments):
    result = subprocess.run([executable, operation, *arguments], capture_output=True, timeout=20)
    if result.returncode:
        raise RuntimeError(f"{Path(executable).name} {operation}: {result.stderr.decode(errors='replace')}")
    return result.stdout


@contextmanager
def identity_in_keychain(binary, directory):
    make_certificates = runpy.run_path(str(TESTS.parent.parent / "tls/tests/check.py"))["certificates"]
    make_certificates(directory)
    leaf = directory / "localhost.pem"
    other = directory / "wrong.example.pem"
    der = checked("/usr/bin/openssl", "x509", "-in", leaf, "-outform", "DER")
    different_der = checked("/usr/bin/openssl", "x509", "-in", other, "-outform", "DER")
    identity = directory / "localhost.p12"
    identity_password = secrets.token_hex(16)
    checked("/usr/bin/openssl", "pkcs12", "-export", "-out", identity, "-inkey", directory / "localhost.key",
            "-in", leaf, "-passout", f"pass:{identity_password}")

    def security(operation, *arguments):
        return checked("/usr/bin/security", operation, *arguments)

    keychain = directory / "identity.keychain-db"
    search_list = security("list-keychains", "-d", "user")
    try:
        security("create-keychain", "-p", secrets.token_hex(16), keychain)
        security("import", identity, "-k", keychain, "-P", identity_password, "-T", binary, "-x")
        yield keychain, der, different_der, directory / "root.pem"
    finally:
        if keychain.exists():
            security("delete-keychain", keychain)
        assert security("list-keychains", "-d", "user") == search_list


def live(binary, directory):
    def expect(keychain, certificate, status):
        result = subprocess.run([binary, keychain], input=certificate, capture_output=True, timeout=12)
        assert (result.returncode, result.stdout, result.stderr) == (status, b"", b""), result

    with identity_in_keychain(binary, directory) as (keychain, der, different_der, _):
        expect(keychain, b"", 3)
        expect(keychain, b"malformed certificate", 3)
        expect("", der, 4)
        # Secure Transport's keychain API can open a reference to an absent
        # path. Identity lookup in that reference must still fail.
        expect(directory / "absent.keychain-db", der, 5)
        expect(keychain, different_der, 5)
        expect(keychain, der, 0)
        expect(keychain, der, 0)
    print("Keychain-backed TLS context, explicit identity selection, and release checks passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--binary", type=Path)
    source.add_argument("--compiler", type=Path)
    parser.add_argument("--verifier", type=Path)
    parser.add_argument("--bootstrap", type=Path, help="fetch dependencies when using a raw self-hosted compiler")
    parser.add_argument("--no-live", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="truss-tls-server-context-") as temporary:
        directory = Path(temporary)
        verifier = args.verifier.resolve() if args.verifier else None
        bootstrap = (args.bootstrap or verifier or args.compiler)
        binary = args.binary.resolve() if args.binary else build(args.compiler.resolve(), verifier, bootstrap.resolve(), directory / "app")
        if not args.no_live:
            live(binary, directory)
