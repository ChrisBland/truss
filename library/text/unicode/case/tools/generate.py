"""Rebuild pinned Unicode 16.0.0 case tables from three local UCD inputs."""
import argparse
from collections import defaultdict
import hashlib
from pathlib import Path

PINNED = {
    "UnicodeData.txt": "ff58e5823bd095166564a006e47d111130813dcf8bf234ef79fa51a870edb48f",
    "SpecialCasing.txt": "8d5de354eef79f2395a54c9c7dcebbaf3d30fc962d0f85611ea97aa973a0c451",
    "DerivedCoreProperties.txt": "39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd",
}
SCALAR_BASE = 1 << 21
PAGE_SIZE = 64
GROUP_PAGES = 8
START = "    // BEGIN GENERATED CASE TABLES\n"
END = "    // END GENERATED CASE TABLES\n"


def read_ucd(directory):
    result = {}
    for filename, expected in PINNED.items():
        data = (directory / filename).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"{filename} differs from the Unicode 16.0.0 input")
        result[filename] = data.decode("utf-8")
    return result


def mappings(data):
    upper, lower = {}, {}
    for row in data["UnicodeData.txt"].splitlines():
        fields = row.split(";")
        scalar = int(fields[0], 16)
        for index, table in ((12, upper), (13, lower)):
            if fields[index]:
                table[scalar] = (int(fields[index], 16),)
    for row in data["SpecialCasing.txt"].splitlines():
        specification = row.partition("#")[0].strip()
        if not specification:
            continue
        key, lower_case, _, upper_case, condition, *_ = map(str.strip, specification.split(";"))
        if condition:
            if condition == "Final_Sigma":
                assert key == "03A3" and lower_case == "03C2" and upper_case == "03A3"
            else:
                assert condition.split()[0] in ("lt", "tr", "az")
            continue
        scalar = int(key, 16)
        for spelling, table in ((lower_case, lower), (upper_case, upper)):
            table[scalar] = tuple(int(point, 16) for point in spelling.split())
    return lower, upper


def property_boundaries(text):
    events = defaultdict(lambda: [0, 0])
    for row in text.splitlines():
        rule = row.partition("#")[0].strip()
        if not rule:
            continue
        bounds, property_name, *_ = map(str.strip, rule.split(";"))
        if property_name not in ("Cased", "Case_Ignorable"):
            continue
        start, _, last = bounds.partition("..")
        point = int(start, 16)
        end = int(last or start, 16) + 1
        property_index = 0 if property_name == "Cased" else 1
        events[point][property_index] += 1
        events[end][property_index] -= 1
    active = [0, 0]
    boundaries = [(0, 0)]
    for key, changes in sorted(events.items()):
        active = [before + added for before, added in zip(active, changes)]
        assert all(p in (0, 1) for p in active)
        value = 2 if active[1] else active[0]
        if value != boundaries[-1][1]:
            boundaries.append((key, value))
    return [(point, 4 * point + kind) for point, kind in boundaries]


def table_lines(name, entries, word_type, result_type, find, expansions=()):
    pages = [entries[start:start + PAGE_SIZE] for start in range(0, len(entries), PAGE_SIZE)]
    groups = [pages[start:start + GROUP_PAGES] for start in range(0, len(pages), GROUP_PAGES)]
    declaration = f"    private function {name}(scalar: UInt32) -> {result_type}"
    conditions = "        requires scalar <= 1114111 terminates"
    lines = [declaration, conditions, "    {"]
    for scalar, value in expansions:
        lines.append(f"        if scalar == {scalar} {{ return {value} }}")
    for index, group in enumerate(groups[1:]):
        lines.append(f"        if scalar < {group[0][0][0]} {{ return {name}_group_{index}(scalar) }}")
    lines.extend((f"        {name}_group_{len(groups) - 1}(scalar)", "    }"))
    for index, group in enumerate(groups):
        lines.extend(("", declaration.replace(name, f"{name}_group_{index}"), conditions, "    {"))
        for page_index, page in enumerate(group):
            final = page_index == len(group) - 1
            indent = "        " if final else "            "
            if not final:
                lines.append(f"        if scalar < {group[page_index + 1][0][0]} {{")
            lines.append(f"{indent}let entries: [{word_type}; {len(page)}] = [")
            values = [str(value) for _, value in page]
            for start in range(0, len(values), 4):
                lines.append(f"{indent}    {', '.join(values[start:start + 4])},")
            lines.append(f"{indent}]")
            lines.append(f"{indent}{'' if final else 'return '}{find}(scalar, &entries)")
            if not final:
                lines.append("        }")
        lines.append("    }")
    return lines


def mapping_lines(name, table):
    entries = []
    triples = []
    for key, values in sorted(table.items()):
        if values == (key,):
            continue
        assert 1 <= len(values) <= 3 and all(0 < point <= 0x10FFFF for point in values)
        payload = sum(point * SCALAR_BASE ** index for index, point in enumerate(values))
        if len(values) == 3:
            triples.append((key, payload))
        else:
            entries.append((key, key * SCALAR_BASE ** 2 + payload))
    return table_lines(name, entries, "UInt64", "UInt64", "find_mapping", triples)


def generate(ucd, provider):
    data = read_ucd(ucd)
    lower, upper = mappings(data)
    tables = [
        mapping_lines("lowercase_mapping", lower),
        mapping_lines("uppercase_mapping", upper),
        table_lines("context_for", property_boundaries(data["DerivedCoreProperties.txt"]),
                    "UInt32", "UInt8", "context_at"),
    ]
    source = provider.read_text()
    before, after = source.split(START)
    _, tail = after.split(END)
    provider.write_text(before + START + "\n\n".join("\n".join(table) for table in tables) + "\n" + END + tail)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ucd", type=Path, help="local directory containing the pinned UCD files")
    parser.add_argument("provider", type=Path, help="Truss provider with generated table markers")
    args = parser.parse_args()
    generate(args.ucd, args.provider)
