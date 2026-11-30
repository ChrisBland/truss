#!/bin/sh
set -eu

image=$(CDPATH= cd -- "$(dirname -- "$1")" && pwd -P)/$(basename -- "$1")
work=$(mktemp -d /tmp/truss-descriptor-path.XXXXXX)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH= cd -- "$work" && pwd -P)

check() (
    cd "$1"
    # Force a multi-digit descriptor and provide a nonabsolute procfs target.
    exec 3</ 4</ 5</ 6</ 7</ 8</ 9</
    result=0
    printf pipe | "$image" > "$work/stdout" 2> "$work/stderr" || result=$?
    if [ "$result" != "$2" ] || [ -s "$work/stdout" ] || [ -s "$work/stderr" ]; then
        printf 'expected descriptor-path status %s, got %s\n' "$2" "$result" >&2
        cat "$work/stdout" "$work/stderr" >&2
        exit 1
    fi
)

: > "$work/removed"
check "$work" 42
test ! -e "$work/removed"

# Leave enough room for a last component within Linux NAME_MAX.
component=$(printf '%0250d' 0 | tr 0 x)
parent=$work
while [ "$((${#parent} + 251))" -lt 1022 ]; do
    parent=$parent/$component
    mkdir "$parent"
done
prefix=$(printf '%.*s' "$((1022 - ${#parent} - 1))" "$component")
fits=$parent/${prefix}x
full=$parent/${prefix}xx
mkdir "$fits" "$full"
test "${#fits}" = 1023
test "${#full}" = 1024
check "$fits" 44
check "$full" 43
printf 'descriptor paths match the procfs output and exact 1024-byte boundary\n'
