"""Compare audited native socket table suffixes and check projection guards."""

import sys
from pathlib import Path


# The C0 verified fixture uses all exported sockets in these providers.
# Each extent covers the complete ordered socket-thunk group for the fixture.
CASES = {
    "tcp": (483, (4, 16, 28)),
    "tcp-reactor": (483, (4, 16, 28)),
    "udp": (346, (16, 28)),
    "unix": (379, (4, 106)),
    "unix-reactor": (379, (4, 106)),
}


def guard(extent):
    return bytes((0x48, 0x83, 0xFA, extent, 0x74, 0x02, 0x0F, 0x0B))


def check(root):
    for role, (tail, projections) in CASES.items():
        reference = (root / "c0" / role).read_bytes()
        self_hosted = (root / "c2" / role).read_bytes()
        assert len(reference) > tail and len(self_hosted) > tail, role
        assert reference[-tail:] == self_hosted[-tail:], role
        for extent in projections:
            assert guard(extent) in self_hosted[:-tail], (role, extent)
        print(f"{role}: offline source and replay, verified C0 thunk suffix and C2 extent guards agree")

    original = (root / "c2" / "tcp").read_bytes()
    changed = original.replace(guard(16), guard(15))
    assert changed != original and len(changed) == len(original)
    output = root / "c2" / "bad-projection"
    output.write_bytes(changed)
    output.chmod(0o755)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
