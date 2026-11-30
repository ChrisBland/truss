#!/bin/sh
set -eu
peer=$1
certificates=$2
shift 2
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-counted-peer.XXXXXX")
pid=
trap 'if [ -n "$pid" ]; then kill "$pid" 2>/dev/null || :; wait "$pid" 2>/dev/null || :; fi; rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkfifo "$work/port"

check_peer() {
    image=$1
    identity=$2
    anchor=$3
    accepts=$4
    closure=$5
    expected=$6
    env -i "$peer" "$certificates/server.pem" "$certificates/server.key" 13 2 "$accepts" "$closure" \
        > "$work/port" 2> "$work/server.log" &
    pid=$!
    if ! IFS= read -r port < "$work/port"; then
        cat "$work/server.log" >&2
        exit 1
    fi
    case "$port" in ''|*[!0-9]*) exit 1 ;; esac
    status=0
    env -i "$image" "$port" "$identity" "$certificates/$anchor" 2 || status=$?
    if [ "$status" -ne "$expected" ]; then
        printf '%s returned %s for %s, expected %s\n' "$image" "$status" "$closure" "$expected" >&2
        cat "$work/server.log" >&2
        exit 1
    fi
    if ! wait "$pid"; then
        pid=
        cat "$work/server.log" >&2
        exit 1
    fi
    pid=
    printf '%s passed %s exit %s\n' "$image" "$closure" "$expected"
}

for image do
    check_peer "$image" fixture.local trusted.pem yes close 0
    check_peer "$image" fixture.local trusted.pem yes truncate 28
    check_peer "$image" wrong.local trusted.pem no close 12
    check_peer "$image" fixture.local wrong.pem no close 13
done
