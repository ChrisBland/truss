"""Audit the ordered-search release's source binding and portable caller identity."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


FIXTURE = Path(__file__).resolve().parent
LIBRARY = FIXTURE.parents[3]
SORT = LIBRARY / "collections/sort"
RELEASES = {
    ("sort", "1.0.0"): SORT,
    ("inline-sort", "1.0.0"): SORT / "inline",
    ("bytes", "1.0.0"): LIBRARY / "memory/bytes",
    ("inline-bytes", "1.0.0"): LIBRARY / "memory/bytes/inline",
}
PROVIDER = Path("packages/truss/collections/sort/inline/1.0.0/inline_sort.truss")
ENV = {**os.environ, "PATH": "/nonexistent"}


def run(compiler, action, package, *options, check=True):
    return subprocess.run(
        [compiler, action, package, *options], env=ENV, check=check,
        capture_output=True, text=True, timeout=90,
    )


def prepare(package, staged_store):
    package.mkdir()
    for input_file in sorted(FIXTURE.glob("*.truss")):
        shutil.copyfile(input_file, package / input_file.name)
    for (name, version), published in RELEASES.items():
        coordinate = Path("truss") / name / version
        source = staged_store / coordinate if staged_store else published
        for filename in ("package.truss", name.replace("-", "_") + ".truss"):
            assert (source / filename).read_bytes() == (published / filename).read_bytes(), source
        shutil.copytree(source, package / "packages" / coordinate)


def executable_body(module, signature, first_statement):
    function = module.split(signature, 1)[1]
    first = function.index(f"\n        {first_statement}\n")
    lines = function[first:].split("\n    }\n", 1)[0].splitlines()
    retained = [
        line.strip() for line in lines
        if line.strip()
        and not line.lstrip().startswith(("//", "proof {", "invariant ", "decreases "))
    ]
    assert retained and retained[0] == first_statement
    return " ".join(" ".join(retained).split())


def verify_source_binding():
    source = RELEASES["inline-sort", "1.0.0"].joinpath("inline_sort.truss").read_text()

    first = "let mutable low: UnsignedWord = 0"
    stock = executable_body(source, "    private function lower_bound_word(", first)
    checked = executable_body(source, "    private function lower_bound_ordered_word(", first)
    assert checked == stock
    old_call = "let index = lower_bound_word(keys, key)"
    new_call = "let index = lower_bound_ordered_word(keys, key)"
    stock = executable_body(source, "    function binary_search_word(", old_call)
    checked = executable_body(source, "    function binary_search_ordered_word(", new_call)
    assert checked.replace(new_call, old_call, 1) == stock


def replace_once(path, before, after):
    old = path.read_text()
    assert old.count(before) == 1, (path, before)
    path.write_text(old.replace(before, after))


def native(compiler, package):
    run(compiler, "lock", package)
    run(compiler, "build", package)
    run(compiler, "check", package, "--replay-only")
    executable = package / "build/aarch64-apple-darwin/ordered-word-search"
    subprocess.run([executable], env=ENV, check=True, timeout=20)


def verify(c0, c2, staged_store, root):
    verify_source_binding()
    controls = [
        (
            PROVIDER,
            "            if keys[middle] < key {\n",
            "            if keys[middle] <= key {\n",
            {"proof.assertion", "proof.call-precondition", "proof.loop-invariant-back"},
        ),
        (
            PROVIDER,
            "            proof { apply word_suffix_excludes(keys, key, index) }\n",
            "",
            {"proof.postcondition", "proof.unestablished"},
        ),
    ]
    for stage, compiler in (("c0", c0), ("c2", c2)):
        for number, (relative, before, after, codes) in enumerate(controls):
            candidate = root / f"{stage}-control-{number}"
            prepare(candidate, staged_store)
            replace_once(candidate / relative, before, after)
            run(compiler, "lock", candidate)
            rejected = run(compiler, "check", candidate, "--diagnostic-format=json", check=False)
            assert rejected.returncode and json.loads(rejected.stderr)["code"] in codes, rejected

    caller = root / "ordered.caller"
    original = root / "original"
    prepare(original, staged_store)
    run(c0, "lock", original)
    run(c0, "prove-caller", original, "-o", caller)
    pin = hashlib.sha256(caller.read_bytes()).hexdigest()
    alternate = root / "alternate"
    prepare(alternate, staged_store)
    replace_once(
        alternate / PROVIDER,
        "        if index < keys.len and keys[index] == key { Some(index) } else {\n",
        "        if index < keys.len and keys[index] == key {\n"
        "            let found = index\n"
        "            Some(found)\n"
        "        } else {\n",
    )
    native(c2, alternate)
    replay = run(
        c0, "check-caller", alternate, "--caller-evidence", caller, "--caller-pin", pin,
    )
    assert f"caller-sha256 {pin}" in replay.stdout, replay
    print(f"Sort 1.6 ordered search and portable caller {pin} passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bootstrap", type=Path)
    parser.add_argument("self_hosted", type=Path)
    parser.add_argument("--staged-store", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="truss-ordered-search-") as temporary:
        verify(args.bootstrap.resolve(), args.self_hosted.resolve(), args.staged_store, Path(temporary))
