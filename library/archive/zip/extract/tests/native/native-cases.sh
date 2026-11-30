#!/bin/sh
set -eu

vectors=$3

expect() {
    expected_status=$1
    expected_counts=$2
    case_name=$3
    shift 3
    result=0
    counts=$("$image" "$root" "$@" < "$vectors/$case_name.zip") || result=$?
    if [ "$result" -ne "$expected_status" ] || [ "$counts" != "$expected_counts" ]; then
        printf '%s %s expected status %s with counts %s, got %s with %s\n' \
            "$stage" "$case_name" "$expected_status" "$expected_counts" "$result" "$counts" >&2
        return 1
    fi
}

absent() {
    [ ! -e "$1" ]
    [ ! -L "$1" ]
}

run_stage() (
    stage=$1
    image=$2
    mkdir -p "$stage/root/one/two/three/four/five/six/seven/eight" "$stage/outside"
    cd "$stage"
    root="$PWD/root"
    final="$root/one/two"
    staging="$final/.truss-archive-stage"
    outside="$PWD/outside"

    {
        printf '\000'
        head -c 4095 /dev/zero | tr '\000' a
        printf '\377'
        head -c 4099 /dev/zero | tr '\000' a
        printf '\n'
    } > payload
    printf 'retained\n' > preserved
    printf 'alpha' > alpha
    printf 'beta' > beta
    printf 'eight' > eight

    expect 0 '1 8197' one
    cmp payload "$final/data"
    absent "$staging"
    expect 0 '1 0' empty-file
    [ -f "$final/empty" ]
    [ ! -s "$final/empty" ]
    expect 0 '1 8197' leaf
    cmp payload "$root/leaf"
    absent "$root/.truss-archive-stage"
    expect 0 '0 0' no-members
    expect 0 '1 5' depth
    cmp eight "$final/three/four/five/six/seven/deep"
    expect 2 '0 0' deep
    absent "$final/three/four/five/six/seven/eight/too-far"

    cp preserved "$final/existing"
    expect 5 '0 0' existing
    cmp preserved "$final/existing"
    absent "$staging"

    cp preserved "$outside/target"
    ln -s "$outside" "$root/escape"
    ln -s "$outside/target" "$final/link"
    ln -s "$outside/missing" "$final/dangling"
    expect 3 '0 0' escape
    expect 5 '0 0' link
    expect 5 '0 0' dangling
    [ -L "$final/link" ]
    [ -L "$final/dangling" ]
    cmp preserved "$outside/target"
    absent "$outside/created"
    absent "$outside/missing"
    absent "$staging"

    expect 2 '0 0' staging
    expect 2 '0 0' absolute
    expect 2 '0 0' directory
    expect 3 '0 0' missing
    absent "$outside/created"
    absent "$staging"

    cp preserved "$staging"
    expect 4 '0 0' blocked
    cmp preserved "$staging"
    absent "$final/blocked"
    rm "$staging"
    ln -s "$outside/target" "$staging"
    expect 4 '0 0' blocked
    [ -L "$staging" ]
    cmp preserved "$outside/target"
    absent "$final/blocked"
    rm "$staging"

    # Ignore SIGXFSZ so a write beyond the first block returns an error
    # after actual partial progress and exercises stage rollback.
    (
        ulimit -f 1
        trap '' XFSZ
        expect 6 '0 0' rollback
    )
    absent "$final/rollback"
    absent "$staging"

    expect 2 '0 0' traversal
    expect 12 '0 0' duplicate
    expect 12 '0 0' prefix
    expect 12 '0 0' reverse-prefix
    expect 11 '0 0' symlink
    expect 17 '0 0' crc
    expect 16 '0 0' bad-deflate
    expect 10 '0 0' wrong-count
    expect 13 '0 0' overlap
    expect 14 '0 0' two m
    expect 14 '0 0' two b
    expect 15 '0 0' two s
    absent "$root/first"
    absent "$final/second"
    absent "$final/mapped-link"
    absent "$root/overlap-a"
    absent "$root/overlap-b"
    absent "$outside/created"
    absent "$staging"

    expect 0 '2 9' two
    cmp alpha "$root/first"
    cmp beta "$final/second"
    expect 0 '2 9' zip64
    cmp alpha "$root/zip64-first"
    cmp beta "$final/zip64-second"
    expect 5 '1 5' prefix-published
    cmp alpha "$root/published"
    cmp preserved "$final/existing"
    absent "$staging"
    absent "$root/.truss-archive-stage"

    printf '%s passed rooted classic/ZIP64 extraction, preflight and rollback\n' "$stage"
)

run_stage c0 "$1"
run_stage c2 "$2"
