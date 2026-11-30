#!/bin/sh
set -eu

fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
vec=${fixture%/tests/grow-push}
if [ "$#" -ne 2 ]; then
    printf '%s\n' 'usage: check.sh <bootstrap> <self-hosted>' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
checkout=$(CDPATH= cd -- "$vec/../../.." && pwd -P)

work=$(mktemp -d "${TMPDIR:-/tmp}/truss-vec-push.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
index=0
negative_cases='grow-push-prefix-reject grow-push-value-reject grow-push-stale-reject grow-push-failure-reject'
for tool in "$1" "$2"; do
    compiler=$(command -v "$tool")
    suite=$work/$index
    mkdir -p "$suite/tests"
    cp "$vec/package.tests" "$suite/"
    for case_name in grow-push $negative_cases; do
        source=$vec/tests/$case_name
        package=$suite/tests/$case_name
        mkdir "$package"
        cp "$source/package.truss" "$source/package.lock" "$source/main.truss" "$package/"
        TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin "$package"
        env PATH=/nonexistent "$compiler" lock "$package"
        cmp "$source/package.lock" "$package/package.lock"
    done
    for case_name in grow-push grow-push-replay $negative_cases; do
        env PATH=/nonexistent "$compiler" test "$suite" --case "$case_name"
    done
    index=$((index + 1))
done
