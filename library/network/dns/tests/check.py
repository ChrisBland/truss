#!/usr/bin/env python3
"""Check the Darwin SDK premises and resolve the local name with both compilers."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FIXTURE = Path(__file__).resolve().parent
LIBRARY = FIXTURE.parents[2]
OFFLINE = {**os.environ, "PATH": "/nonexistent", "LC_ALL": "C"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--build-only", action="store_true", help="check SDK layout and linked adapters without a lookup")
    arguments = parser.parse_args()
    bootstrap = arguments.bootstrap.resolve()
    subprocess.run(["/usr/bin/clang", "-arch", "arm64", "-fsyntax-only", FIXTURE / "abi.c"],
                   check=True, timeout=30)
    with tempfile.TemporaryDirectory(prefix="truss-dns-test-") as root:
        for label, compiler in (("c0", bootstrap), ("c2", arguments.self_hosted.resolve())):
            package = Path(root) / label
            package.mkdir()
            for name in ("package.truss", "package.lock", "main.truss"):
                shutil.copyfile(FIXTURE / name, package / name)
            subprocess.run(
                [bootstrap, "fetch", "--offline", "--locked", "--target", "aarch64-apple-darwin", package],
                check=True, env={**os.environ, "TRUSS_LIBRARY_ROOT": str(LIBRARY.parent)}, timeout=180,
            )
            image = package / "dns-acceptance"
            subprocess.run([compiler, "build", package, "-o", image], check=True, env=OFFLINE, timeout=30)
            if not arguments.build_only:
                subprocess.run([image], check=True, env=OFFLINE, timeout=15)
            if label == "c2":
                receipt = subprocess.check_output([bootstrap, "verify", package, "--host", "--image", image],
                                                  text=True, env=OFFLINE, timeout=30)
                if (not receipt.startswith("verified 2 linked host ABI adapters\n")
                        or receipt.count(" getaddrinfo\n") != 2 or receipt.count(" freeaddrinfo\n") != 2
                        or "assumption darwin.libSystem.getaddrinfo.owned-address-list.v1\n" not in receipt
                        or "assumption darwin.libSystem.freeaddrinfo.release-address-list.v1\n" not in receipt):
                    raise ValueError(f"DNS host receipt does not bind both adapters and imports\n{receipt}")
                print(receipt, end="")
    if arguments.build_only:
        print("Darwin DNS SDK layout and linked adapter checks passed.")
    else:
        print("Darwin DNS localhost IPv4 and IPv6 checks passed with both compilers.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
