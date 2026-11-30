"""Regenerate Truss normalization tables and binary references from pinned UCD files."""

import argparse
from functools import cache
from hashlib import sha256
from pathlib import Path
from struct import pack


SOURCES = {
    "UnicodeData.txt": "ff58e5823bd095166564a006e47d111130813dcf8bf234ef79fa51a870edb48f",
    "DerivedNormalizationProps.txt": "4d4c03892dea9146d674b686e495df2d55a28d071ac474041d73518f887abddc",
    "NormalizationTest.txt": "d811971453e7075e1ad56fb1b301eece5aa80757b81f6156e74a1bfb3ae5ceb1",
}
SCALAR = 1 << 21
PAIR = SCALAR * SCALAR
DECOMPOSITION = PAIR * 2
LAST_SCALAR = 0x10FFFF
PAGE = 64
PAGES_PER_GROUP = 6


def read_checked(directory, name):
    data = (directory / name).read_bytes()
    if sha256(data).hexdigest() != SOURCES[name]:
        raise ValueError(f"Wrong Unicode 16.0.0 identity for {name}")
    return data.decode("utf-8")


def source_tables(directory):
    decompositions = {}
    classes = {}
    range_start = None
    for line in read_checked(directory, "UnicodeData.txt").splitlines():
        fields = line.split(";")
        point = int(fields[0], 16)
        combining = int(fields[3])
        name = fields[1]
        if name.endswith(", First>"):
            range_start = (point, combining)
            continue
        if name.endswith(", Last>"):
            start, value = range_start
            assert combining == value and not fields[5]
            if combining:
                classes.update((code, combining) for code in range(start, point + 1))
            range_start = None
            continue
        if combining:
            classes[point] = combining
        mapping = fields[5]
        if mapping and not mapping.startswith("<"):
            decompositions[point] = tuple(int(value, 16) for value in mapping.split())

    exclusions = set()
    for line in read_checked(directory, "DerivedNormalizationProps.txt").splitlines():
        fields = line.split("#", 1)[0].split(";")
        if len(fields) < 2 or fields[1].strip() != "Full_Composition_Exclusion":
            continue
        limits = fields[0].strip().split("..")
        exclusions.update(range(int(limits[0], 16), int(limits[-1], 16) + 1))

    @cache
    def expand(point):
        if point not in decompositions:
            return (point,)
        return tuple(unit for child in decompositions[point] for unit in expand(child))

    heads = []
    tails = []
    compositions = []
    for point, mapping in sorted(decompositions.items()):
        full = expand(point)
        assert 1 <= len(full) <= 4 and all(full)
        a, b, c, d = full + (0,) * (4 - len(full))
        heads.append((point, point * DECOMPOSITION + 2 * (a * SCALAR + b) + (c != 0)))
        if c:
            tails.append((point, point * PAIR + c * SCALAR + d))
        if len(mapping) == 2 and point not in exclusions:
            first, second = mapping
            assert classes.get(first, 0) == 0
            key = first * SCALAR + second
            compositions.append((key, key * SCALAR + point))
    assert len({key for key, _ in compositions}) == len(compositions)

    # The handwritten fast paths depend on these leading ranges.
    assert min(classes) == 768 and min(decompositions) == 192
    assert min(key % SCALAR for key, _ in compositions) == 768
    starts = [(0, 0)]
    for point in sorted(set(classes) | {point + 1 for point in classes}):
        value = classes.get(point, 0)
        if value != (starts[-1][1] % 256):
            starts.append((point, point * 256 + value))
    return starts, heads, tails, sorted(compositions)


def truss_table(name, key_type, result_type, key_bound, rows, reader):
    pages = [rows[at:at + PAGE] for at in range(0, len(rows), PAGE)]
    groups = [pages[at:at + PAGES_PER_GROUP] for at in range(0, len(pages), PAGES_PER_GROUP)]
    signature = f"(key: {key_type}) -> {result_type}\n        requires key <= {key_bound}\n        terminates"
    lines = [f"    private function {name}{signature} {{"]

    for group, following in enumerate(groups[1:]):
        lines.append(f"        if key < {following[0][0][0]} {{ return {name}_group_{group}(key) }}")
    lines.extend((f"        {name}_group_{len(groups) - 1}(key)", "    }", ""))
    item_type = "UInt32" if result_type == "UInt8" else "UInt64"

    for index, group in enumerate(groups):
        lines.append(f"    private function {name}_group_{index}{signature} {{")
        for offset, page in enumerate(group):
            final = offset + 1 == len(group)
            inner = "        " if final else "            "
            if not final:
                lines.append(f"        if key < {group[offset + 1][0][0]} {{")
            lines.append(f"{inner}let values: [{item_type}; {len(page)}] = [")
            stride = 6 if item_type == "UInt32" else 4
            for at in range(0, len(page), stride):
                values = ", ".join(str(value) for _, value in page[at:at + stride])
                lines.append(f"{inner}    {values},")
            lines.append(f"{inner}]")
            expression = reader.replace("TABLE", "&values")
            lines.append(f"{inner}{'' if final else 'return '}{expression}")
            if not final:
                lines.append("        }")
        lines.extend(("    }", ""))
    return "\n".join(lines)


def vectors(directory):
    cases = []
    for line in read_checked(directory, "NormalizationTest.txt").splitlines():
        content = line.split("#", 1)[0].strip()
        if not content or content.startswith("@"):
            continue
        pieces = content.removesuffix(";").split(";")
        assert len(pieces) == 5
        columns = [bytes("".join(chr(int(value, 16)) for value in piece.split()), "utf-8") for piece in pieces]
        sizes = [len(column) for column in columns]
        assert max(sizes) < 256
        cases.append(pack("5B", *sizes) + b"".join(columns))
    return pack(">I", len(cases)) + b"".join(cases), len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ucd", type=Path)
    parser.add_argument("provider", type=Path)
    parser.add_argument("vectors", type=Path)
    args = parser.parse_args()
    starts, heads, tails, compositions = source_tables(args.ucd)
    tables = [
        truss_table("class_mapping", "UInt32", "UInt8", LAST_SCALAR, starts, "class_in_page(key, TABLE)"),
        truss_table("decomposition_mapping", "UInt64", "UInt64", LAST_SCALAR, heads, "lower_bound(key * DECOMP_RADIX, TABLE)"),
        truss_table("decomposition_tail", "UInt64", "UInt64", LAST_SCALAR, tails, "lower_bound(key * PAIR_RADIX, TABLE)"),
        truss_table("composition_mapping", "UInt64", "UInt64", LAST_SCALAR * (SCALAR + 1), compositions, "lower_bound(key * SCALAR_RADIX, TABLE)"),
    ]
    before, separator, generated = args.provider.read_text().partition("    // BEGIN GENERATED NORMALIZATION TABLES\n")
    assert separator
    _, end, after = generated.partition("    // END GENERATED NORMALIZATION TABLES\n")
    assert end
    args.provider.write_text(before + separator + "\n".join(tables) + end + after)
    reference, count = vectors(args.ucd)
    args.vectors.write_bytes(reference)
    print(f"{len(starts)} class starts, {len(heads)} decompositions, {len(tails)} long decompositions, "
          f"{len(compositions)} composition pairs, {count} normalization vectors")


if __name__ == "__main__":
    main()
