#!/bin/sh
set -eu

if [ "$#" -eq 4 ] && [ "$3" = --staged-store ]; then
    store=$4/truss
elif [ "$#" -eq 2 ]; then
    store=
else
    printf '%s\n' 'usage: check.sh <bootstrap> <self-hosted> [--staged-store <packages>]' >&2
    exit 2
fi

fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
vec=${fixture%/tests/reserve-extra}
contract="$vec"
provider="$vec/inline"
if [ -n "$store" ]; then
    contract="$store/collections/vec/1.0.0"
    provider="$store/collections/vec/inline/1.0.0"
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/truss-vec-reserve.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
index=0
for tool in "$1" "$2"; do
    compiler=$(command -v "$tool")
    suite="$work/$index"
    package="$suite/tests/reserve-extra"
    mkdir -p "$package/packages/truss/collections/vec" "$package/packages/truss/collections/vec/inline"
    cp "$vec/package.tests" "$suite/package.tests"
    cp "$fixture/package.truss" "$fixture/main.truss" "$package/"
    cp -R "$contract" "$package/packages/truss/collections/vec/1.0.0"
    cp -R "$provider" "$package/packages/truss/collections/vec/inline/1.0.0"
    env PATH=/nonexistent "$compiler" lock "$package"
    cmp "$fixture/package.lock" "$package/package.lock"
    env PATH=/nonexistent "$compiler" test "$suite" --case reserve-extra
    env PATH=/nonexistent "$compiler" check "$package" --replay-only
    printf '%s\n' "$compiler passed the Vec reserve proof, replay, and runtime case"
    index=$((index + 1))
done
