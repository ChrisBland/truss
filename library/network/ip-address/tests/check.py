#!/usr/bin/env python3
"""Compare the shipped numeric IP parser with Python's address model."""

import ipaddress
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


IP_ADDRESS = Path(__file__).resolve().parents[1]
FIXTURE = IP_ADDRESS / "tests" / "literals"


def cases():
    addresses = ("::", "::1", "1::", "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff",
                 "2001:0DB8:abcd:1234:0123:FE00:4321:abcd", "::ffff:192.0.2.128",
                 "1:2:3:4:5:6:1.2.3.4", "ffff:ffff:ffff:ffff:ffff:ffff:255.255.255.255",
                 "0.0.0.0", "127.0.0.1", "255.255.255.255")
    for literal in addresses:
        model = ipaddress.ip_address(literal)
        yield literal, model, 0
        if model.version == 6:
            yield literal + "%4294967295", model, 4294967295
    for at in range(7):
        parts = [f"{0xa105 + i * 173:x}" for i in range(6)]
        literal = ":".join(parts[:at]) + "::" + ":".join(parts[at:])
        yield literal, ipaddress.IPv6Address(literal), 0
    yield "012.001.000.001", ipaddress.IPv4Address("12.1.0.1"), 0
    yield "fe80::100%17", ipaddress.IPv6Address("fe80::100"), 17

    invalid = ("", ":", ":::1", "1:::2", "::1:", "1:2:3:4:5:6:7:8::", "::1::2",
               "1:2:3:4:5:6:7", "1:2:3:4:5:6:7:8:9", "12345::1", "::aZ", "::01.2.3.4",
               "1:2:3:4:5:6::1.2.3.4", "::1.2.3.256", "::1.2.3.4:5", "::1%", "::1%en0",
               "::1%4294967296", "::1%1%2", "::1%00000000000", "[::1]", " ::1", "::1 ",
               "127.0.0.1%1", "127.0.1", "127.0.0.", "127.0.0.1.2", "127.0000.0.1", "localhost")
    for literal in invalid:
        yield literal, None, 0


def corpus_source(tested):
    source = "function check_literal_corpus() -> UInt8 {\n"
    for number, (literal, model, scope) in enumerate(tested, 1):
        family = 0 if model is None else model.version
        value = 0 if model is None else int(model)
        high, low = divmod(value, 2**64)
        source += f"    if same(&{json.dumps(literal)}, {family}, {high}, {low}, {scope}) == false {{ return {number} }}\n"
    return source + "    0\n}\n"


def check(compiler):
    tested = list(cases())
    assert (FIXTURE / "corpus.truss").read_text() == corpus_source(tested), "numeric IP reference corpus changed"

    with tempfile.TemporaryDirectory(prefix="truss-ip-address-tests-") as directory:
        package = Path(directory)
        for name in ("package.truss", "package.lock", "main.truss", "corpus.truss"):
            shutil.copyfile(FIXTURE / name, package / name)
        releases = package / "packages" / "truss"
        shutil.copytree(IP_ADDRESS, releases / "network/ip-address" / "1.0.0")
        shutil.copytree(IP_ADDRESS / "inline",
                        releases / "network/ip-address/inline" / "1.0.0")
        for operation, *flags in [("build",), ("check", "--replay-only")]:
            subprocess.run([compiler, operation, package, *flags], check=True, timeout=90,
                           env={**os.environ, "PATH": "/nonexistent"})
        executable = package / "build" / "aarch64-apple-darwin" / "ip-address-tests"
        result = subprocess.run([executable], timeout=5)
        if 1 <= result.returncode <= len(tested):
            raise AssertionError(tested[result.returncode - 1])
        result.check_returncode()
    print(f"{len(tested)} numeric address cases passed")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve(strict=True))
