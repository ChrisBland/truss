"""Generate the checked-in rooted ZIP native fixtures with CPython's zipfile."""

from io import BytesIO
from pathlib import Path
import stat
import struct
import sys
from warnings import catch_warnings, simplefilter
import zipfile
import zlib


def create(items, *, zip64=False):
    data = BytesIO()
    previous = zipfile.ZIP64_LIMIT
    if zip64:
        zipfile.ZIP64_LIMIT = 64
    try:
        with catch_warnings(), zipfile.ZipFile(data, "w") as output:
            simplefilter("ignore", UserWarning)
            for name, body, mode, method in items:
                entry = zipfile.ZipInfo(name)
                entry.create_system = 3
                entry.external_attr = mode << 16
                entry.compress_type = method
                if zip64:
                    with output.open(entry, "w", force_zip64=True) as stream:
                        stream.write(body)
                else:
                    output.writestr(entry, body)
    finally:
        zipfile.ZIP64_LIMIT = previous
    return data.getvalue()


def item(name, body=b"data", mode=stat.S_IFREG | 0o600, method=zipfile.ZIP_STORED):
    return name, body, mode, method


def changed_data(raw, ordinal, transform):
    with zipfile.ZipFile(BytesIO(raw)) as archive:
        start = archive.infolist()[ordinal].header_offset
    name, extras = struct.unpack_from("<HH", raw, start + 26)
    payload = start + 30 + name + extras
    changed = bytearray(raw)
    changed[payload] = transform(changed[payload])
    return changed


def overlapping():
    # A valid stored member encloses another local record inside its payload.
    def local(name, body):
        prefix = struct.pack("<4s5H3I2H", b"PK\x03\x04", 20, 0, 0, 0, 0,
                             zlib.crc32(body), len(body), len(body), len(name), 0)
        return prefix + name + body

    def central(name, body, offset):
        prefix = struct.pack("<4s6H3I5H2I", b"PK\x01\x02", 20, 20, 0, 0, 0, 0,
                             zlib.crc32(body), len(body), len(body), len(name), 0, 0, 0, 0, 0, offset)
        return prefix + name

    embedded = local(b"overlap-b", b"x")
    first = local(b"overlap-a", embedded)
    directory = central(b"overlap-a", embedded, 0) + central(b"overlap-b", b"x", 30 + len(b"overlap-a"))
    end = struct.pack("<4s4H2IH", b"PK\x05\x06", 0, 0, 2, 2, len(directory), len(first), 0)
    return first + directory + end


def main():
    output = Path(sys.argv[1])
    large = b"\0" + b"a" * 4095 + b"\xff" + b"a" * 4099 + b"\n"
    a = item("first", b"alpha")
    b = item("one/two/second", b"beta", method=zipfile.ZIP_DEFLATED)
    two = create([a, b])
    stored = create([a, item("one/two/second", b"beta")])
    wrong_count = bytearray(two)
    struct.pack_into("<HH", wrong_count, len(two) - 14, 1, 1)
    cases = {
        "one": create([item("one/two/data", large, method=zipfile.ZIP_DEFLATED)]),
        "empty-file": create([item("one/two/empty", b"")]),
        "leaf": create([item("leaf", large)]),
        "existing": create([item("one/two/existing")]),
        "escape": create([item("escape/created")]),
        "link": create([item("one/two/link")]),
        "dangling": create([item("one/two/dangling")]),
        "staging": create([item("one/two/.truss-archive-stage")]),
        "blocked": create([item("one/two/blocked")]),
        "absolute": create([item("/escape")]),
        "directory": create([item("one/two/")]),
        "missing": create([item("one/missing/data")]),
        "depth": create([item("one/two/three/four/five/six/seven/deep", b"eight")]),
        "deep": create([item("one/two/three/four/five/six/seven/eight/too-far")]),
        "rollback": create([item("one/two/rollback", large, method=zipfile.ZIP_DEFLATED)]),
        "two": two,
        "zip64": create([item("zip64-first", b"alpha"), item("one/two/zip64-second", b"beta",
                            method=zipfile.ZIP_DEFLATED)], zip64=True),
        "no-members": create([]),
        "traversal": create([a, item("one/two/../../../outside/created")]),
        "duplicate": create([a, item("first")]),
        "prefix": create([a, item("first/child")]),
        "reverse-prefix": create([item("first/child"), a]),
        "symlink": create([a, item("one/two/mapped-link", b"../outside/target", stat.S_IFLNK | 0o777)]),
        "crc": changed_data(stored, 1, lambda value: value ^ 1),
        "bad-deflate": changed_data(two, 1, lambda value: value | 7),
        "wrong-count": wrong_count,
        "overlap": overlapping(),
        "prefix-published": create([item("published", b"alpha"), item("one/two/existing", b"beta")]),
    }
    for name, data in cases.items():
        (output / f"{name}.zip").write_bytes(data)
    with zipfile.ZipFile(BytesIO(cases["zip64"])) as reference:
        assert reference.read("zip64-first") == b"alpha"
        assert reference.read("one/two/zip64-second") == b"beta"


if __name__ == "__main__":
    main()
