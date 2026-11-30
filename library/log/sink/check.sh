#!/bin/sh
set -eu

if [ "$#" -eq 0 ]; then
    printf 'usage: sh library/log/sink/check.sh <log-delivery-executable> ...\n' >&2
    exit 2
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
printf 'ready\n' > "$work/expected"
for image do
    before=$(date +%s)
    "$image" > "$work/out" 2> "$work/err"
    after=$(date +%s)
    cmp "$work/expected" "$work/out"
    test "$(wc -l < "$work/err")" -eq 1
    timestamp=$(sed -n 's/^{"time":\([0-9][0-9]*\),"level":"info","msg":"ready","fields":\[\]}$/\1/p' "$work/err")
    test -n "$timestamp"
    test "$timestamp" -ge "$before"
    test "$timestamp" -le "$after"
    result=0
    "$image" > "$work/out" 2< /dev/null || result=$?
    test "$result" -eq 5
    cmp "$work/expected" "$work/out"
    printf '%s delivered exact stdout and stderr records and reported the failed write\n' "$image"
done
