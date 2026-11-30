#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    printf 'usage: sh check.sh BOOTSTRAP SELF_HOSTED\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$here/../../../../.." && pwd -P)
work=$(mktemp -d "/tmp/truss-imported-sql-owner.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

stage_contract() {
    release="$1/packages/truss/probe/pool-open/1.0.0"
    mkdir -p "$release"
    cp "$here/contract/"* "$release/"
}

expect_rejection() {
    if env PATH=/nonexistent "$truss" proof update "$provider" > "$provider/rejected.log" 2>&1; then
        printf '%s unexpectedly authored a proof\n' "$stage"
        exit 1
    fi
    grep -Eq "$1" "$provider/rejected.log" || { cat "$provider/rejected.log" >&2; exit 1; }
    cmp "$here/provider/package.proof" "$provider/package.proof"
}

check() {
    stage=$1
    truss=$2
    provider="$work/$stage/provider"
    caller="$work/$stage/caller"
    mkdir -p "$provider" "$caller"
    cp "$here/provider/"* "$provider/"
    cp "$here/caller/"* "$caller/"
    stage_contract "$provider"
    stage_contract "$caller"
    published="$caller/packages/truss/probe/pool-open/scripted/1.0.0"
    mkdir -p "$published"
    cp "$here/provider/"* "$published/"
    TRUSS_LIBRARY_ROOT="$checkout" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin "$provider" "$caller"

    env PATH=/nonexistent "$truss" proof check "$provider"
    rm "$provider/package.proof"
    env PATH=/nonexistent "$truss" proof update "$provider"
    cmp "$here/provider/package.proof" "$provider/package.proof"
    env PATH=/nonexistent "$truss" build --offline --locked --replay-only "$caller" -o "$caller/probe"
    "$caller/probe"

    sed 's/D.close(right)/D.close(right); D.close(right)/' "$here/provider/probe.truss" > "$provider/probe.truss"
    expect_rejection 'uninitialized|already moved'

    model_failure='could not prove an affine source obligation|package.proof does not support these declarations yet'
    sed 's/D.idle(right) and D.autocommit(right)/D.idle(left) and D.autocommit(left)/' \
        "$here/provider/probe.truss" > "$provider/probe.truss"
    expect_rejection "$model_failure"
    sed 's/D.autocommit(right)/D.transaction_active(right)/' \
        "$here/provider/probe.truss" > "$provider/probe.truss"
    expect_rejection "$model_failure"
    cp "$here/provider/probe.truss" "$provider/"

    sql_receipt="$provider/packages/truss/database/sql/scripted/1.0.0/package.proof"
    cp "$sql_receipt" "$provider/sql.proof"
    printf 'truss-proof-v1\n' > "$sql_receipt"
    expect_rejection 'evidence pin mismatch|missing or stale package.lock|dependency package.proof pin mismatch'
    cp "$provider/sql.proof" "$sql_receipt"

    contract="$provider/packages/truss/probe/pool-open/1.0.0/open.truss"
    sed '/effects { host_io, read(target) }/a\
        ensures result
' "$here/contract/open.truss" > "$contract"
    env PATH=/nonexistent "$truss" lock --offline "$provider"
    expect_rejection 'could not prove an affine source obligation|could not derive a required package.proof witness'
    printf '%s verified the bound SQL lifetime, native calls, model facts, and five rejections\n' "$stage"
}

check c0 "$bootstrap"
check c2 "$self_hosted"
