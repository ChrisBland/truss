"""Check ranked extraction from an admitted heap with the installed compilers."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


FIXTURE = Path(__file__).resolve().parent
ROOT = FIXTURE.parents[4]
SUPPORT = ROOT / "bootstrap/tests/fixtures"
INLINE_SORT = ROOT / "library/collections/sort/inline/inline_sort.truss"
ENV = {**os.environ, "PATH": "/nonexistent"}
TARGET = Path("build/aarch64-apple-darwin")


def fragment(source, start, stop):
    return source[source.index(start):source.index(stop)]


def with_guarantee(source, guarantee):
    marker = "    terminates\n"
    assert marker in source
    return source.replace(marker, f"        and {guarantee}\n{marker}")


def published_sort(staged_store):
    source = INLINE_SORT.read_text()
    if staged_store:
        staged = staged_store / "truss/collections/sort/inline/1.0.0/inline_sort.truss"
        assert staged.read_bytes() == INLINE_SORT.read_bytes(), staged
    oracle = fragment(source, "    private function exchange_pairs<", "    private function lower_bound_word(")
    oracle = "\n".join(line.removeprefix("    ") for line in oracle.splitlines())
    return (
        oracle.replace("private function ", "function ")
        .replace("Slice<Element>", "Slice<UInt8>")
        .replace("Slice<Value>", "Slice<UInt8>")
        .replace("<Element>", "")
        .replace("<Value>", "")
        .replace("UnsignedWord", "UInt64")
        .replace(
            "keys: &mutable Slice<UInt64>) -> Bool {",
            "keys: &mutable Slice<UInt64>) -> Bool effects "
            "{ read(values), write(values), read(keys), write(keys) } {",
            1,
        )
    )


def assemble(staged_store):
    def read(path):
        return (SUPPORT / path).read_text()

    frame = "keys[0] == old(keys[0])"
    first = read("root-heap-envelope/main.truss")
    terminal = read("terminal-heap-step/main.truss")
    nonroot = read("nonroot-heap-step/main.truss")
    fixture = (FIXTURE / "main.truss").read_text()
    finish_two = fragment(fixture, "function finish_two(", "// The larger root step")
    restoration = fixture[fixture.index("// The larger root step"):]
    pieces = (
        with_guarantee(read("ranked-heap-frontier/left.truss").split("function continue_left(", 1)[0], frame),
        with_guarantee(fragment(read("ranked-heap-frontier/right.truss"),
                                "function frontier_right(", "function continue_right("), frame),
        with_guarantee(nonroot.split("function left_except(", 1)[0], frame),
        with_guarantee(fragment(first, "function first_swap_left(", "function first_swap_right("),
                       "keys[0] == old(keys[1])"),
        with_guarantee(fragment(first, "function first_swap_right(", "function first_sift("),
                       "keys[0] == old(keys[2])"),
        finish_two,
        fragment(terminal, "function done(", "function sift_one_left("),
        with_guarantee(fragment(terminal, "function sift_one_left(", "function left_except("), frame),
        fragment(nonroot, "function left_except(", "function run_nonroot("),
        published_sort(staged_store),
        restoration,
    )
    return "\n\n".join(piece.strip() for piece in pieces) + "\n"


def prepare(package, source):
    contract = package / "packages/demo/ranked-heap-laws/1.0.0"
    provider = package / "packages/demo/inline-ranked-heap-laws/1.0.0"
    contract.mkdir(parents=True)
    provider.mkdir(parents=True)
    (package / "package.truss").write_text(
        'package "heap-restoration" {\n'
        '    requires Laws from "demo/ranked-heap-laws" version "1.0.0"\n'
        '    bind Laws to provider "demo/inline-ranked-heap-laws" version "1.0.0"\n'
        '}\n'
    )
    (contract / "package.truss").write_text('package "demo/ranked-heap-laws" {}\n')
    (contract / "module.truss").write_bytes((FIXTURE / "contract.truss").read_bytes())
    (provider / "package.truss").write_text('package "demo/inline-ranked-heap-laws" {}\n')
    (provider / "module.truss").write_text(
        "implementation InlineLaws of Laws { function ready() -> Bool { true } }\n"
    )
    (package / "main.truss").write_text(source)


def command(compiler, action, package, *options):
    return subprocess.run(
        [compiler, action, package, *options],
        env=ENV, capture_output=True, text=True, timeout=90,
    )


def expect_success(completed):
    assert completed.returncode == 0, completed


def build_and_replay(compiler, package):
    expect_success(command(compiler, "build", package))
    expect_success(command(compiler, "check", package, "--replay-only"))
    return subprocess.run(
        [package / TARGET / "heap-restoration"], env=ENV, capture_output=True, timeout=20,
    )


def replace_once(source, original, replacement):
    assert source.count(original) == 1, original
    return source.replace(original, replacement, 1)


def verify(compiler, package, source):
    prepare(package, source)
    expect_success(command(compiler, "lock", package))
    expect_success(build_and_replay(compiler, package))

    controls = (
        (
            "        invariant if active < keys.len { keys[0] <= keys[active] } else { true }\n",
            "",
            {"proof.call-precondition", "proof.assertion"},
        ),
        (
            "        invariant if active < keys.len { forall(pair, keys.len - active - 1, keys[active + pair] <= keys[(active + 1) + pair]) } else { true }\n",
            "",
            {"proof.call-precondition", "proof.assertion"},
        ),
        (
            "park_preserves_hole(&mutable keys[0..active], &mutable values[0..active]",
            "park_preserves_hole(keys, values",
            {"proof.assertion"},
        ),
    )
    entry = package / "main.truss"
    for original, replacement, codes in controls:
        entry.write_text(replace_once(source, original, replacement))
        rejected = command(compiler, "check", package, "--diagnostic-format=json")
        assert rejected.returncode != 0 and json.loads(rejected.stderr)["code"] in codes, rejected

    # Only the native paired-output comparison can detect this payload mutation.
    entry.write_text(replace_once(source, "    values[slot] = value\n", "    values[slot] = values[0]\n"))
    detached = build_and_replay(compiler, package)
    assert detached.returncode == 1, detached


def with_construction(source):
    promotions = (SUPPORT / "heap-edge-window/promotion.truss").read_text()
    promotions = promotions.split("function first_sift(", 1)[0]
    for name in ("first_swap_left", "first_swap_right"):
        promotions = replace_once(promotions, f"function {name}(", f"function initial_{name}(")
    source = replace_once(
        source,
        "    sift_pairs(values, keys, keys.len, 0);\n"
        "    if inspect_except(&keys, left, right, keys.len) == false { return false }\n"
        "    if extract_all_admitted(keys, values, left, right) != 1 { return false }",
        "    if sort_from_input(keys, values) == false { return false }",
    )
    source = replace_once(
        source,
        "    if native_singleton() == false { return 8 }",
        "    if native_singleton() == false { return 8 }\n"
        "    if native_arbitrary_nonheap() == false { return 9 }\n"
        "    if complete_view_edges() == false { return 10 }",
    )
    return promotions + (FIXTURE / "construction.truss").read_text() + "\n" + source


def verify_complete_sort(compiler, package, source):
    prepare(package, source)
    expect_success(command(compiler, "lock", package))
    expect_success(build_and_replay(compiler, package))

    controls = (
        (
            "    construct_heap(keys, values, shape.left, shape.right);\n",
            "",
            {"proof.call-precondition"},
        ),
        (
            "        at = at - 1\n        construct_heap_at(keys, values, at, left, right)",
            "        if at == 1 { return () }\n"
            "        at = at - 1\n        construct_heap_at(keys, values, at, left, right)",
            {"proof.postcondition", "proof.unestablished"},
        ),
    )
    entry = package / "main.truss"
    for original, replacement, codes in controls:
        entry.write_text(replace_once(source, original, replacement))
        rejected = command(compiler, "check", package, "--diagnostic-format=json")
        assert rejected.returncode != 0 and json.loads(rejected.stderr)["code"] in codes, rejected

    promotion = fragment(source, "function initial_first_swap_left(", "function initial_first_swap_right(")
    detached_promotion = replace_once(promotion, "    values[child] = value\n", "    values[child] = values[start]\n")
    entry.write_text(replace_once(source, promotion, detached_promotion))
    detached = build_and_replay(compiler, package)
    assert 1 <= detached.returncode <= 9, detached


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("installed", type=Path)
    parser.add_argument("--staged-store", type=Path)
    args = parser.parse_args()
    source = assemble(args.staged_store)
    complete = with_construction(source)
    with tempfile.TemporaryDirectory(prefix="truss-heap-extraction-") as directory:
        root = Path(directory)
        for stage, compiler in (("c0", args.bootstrap.resolve()), ("c2", args.installed.resolve())):
            verify(compiler, root / stage, source)
            verify_complete_sort(compiler, root / f"{stage}-complete", complete)
    print("Both stages proved adjacent key order after construction and extraction and matched the published Sort body.")


if __name__ == "__main__":
    main()
