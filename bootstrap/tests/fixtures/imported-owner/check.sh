#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    printf 'usage: sh check.sh BOOTSTRAP SELF_HOSTED\n' >&2
    exit 2
fi
bootstrap=$(command -v "$1")
self_hosted=$(command -v "$2")
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-imported-owner.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

stage() {
    root=$1
    shift
    for entry do
        release="$root/packages/truss/probe/${entry#*:}/1.0.0"
        mkdir -p "$release"
        cp "$here/${entry%:*}/"* "$release/"
    done
}

check() {
    stage_name=$1
    truss=$2
    provider="$work/$stage_name/provider"
    caller="$work/$stage_name/caller"
    mkdir -p "$provider" "$caller"
    cp "$here/holder-inline/"* "$provider/"
    cp "$here/caller/"* "$caller/"
    stage "$provider" cell:cell cell-inline:cell/inline holder:holder
    stage "$caller" cell:cell cell-inline:cell/inline holder:holder holder-inline:holder/inline

    env PATH=/nonexistent "$truss" proof check "$provider"
    env PATH=/nonexistent "$truss" proof update "$provider"
    cmp "$here/holder-inline/package.proof" "$provider/package.proof"
    env PATH=/nonexistent "$truss" build --offline --replay-only "$caller" -o "$caller/probe"
    "$caller/probe"
    sed 's/\&mutable pair.right/\&mutable pair.left/' "$here/caller/main.truss" > "$caller/main.truss"
    if env PATH=/nonexistent "$truss" check --offline --locked "$caller" > "$caller/rejected.log" 2>&1; then
        printf '%s accepted overlapping exclusive field loans\n' "$stage_name" >&2
        exit 1
    fi
    grep -Eq 'aliases an exclusive borrow|conflicting borrow' "$caller/rejected.log" || {
        cat "$caller/rejected.log" >&2
        exit 1
    }

    source="$here/holder-inline/holder_inline.truss"
    for case_name in duplicate consume missing borrowed moved_private; do
        case "$case_name" in
            duplicate) edit='s/I.close(held.token)/I.close(held.token); I.close(held.token)/'
                message='owned field may have already moved|uninitialized after a move' ;;
            consume) edit='s/I.close(held.token)/consume(held)/'
                message='consume requires a resource belonging to this provider' ;;
            missing) edit='s/I.close(held.token)/()/'
                message='must be released or transferred' ;;
            borrowed) edit='s/I.close(held.token)/I.close(held.token); let unused = I.get(\&held.token); ()/'
                message='uninitialized after a move' ;;
            moved_private) edit='s/I.get(\&held.token)/held.token.value/'
                message='owned field extraction requires a named place|unknown local or function' ;;
        esac
        sed "$edit" "$source" > "$provider/holder_inline.truss"
        if env PATH=/nonexistent "$truss" proof update "$provider" > "$provider/rejected.log" 2>&1; then
            printf '%s accepted %s\n' "$stage_name" "$case_name" >&2
            exit 1
        fi
        grep -Eq "$message" "$provider/rejected.log" || { cat "$provider/rejected.log" >&2; exit 1; }
        cmp "$here/holder-inline/package.proof" "$provider/package.proof"
    done
    printf '%s verified imported ownership, exact replay, and all six rejections\n' "$stage_name"
}

check c0 "$bootstrap"
check c2 "$self_hosted"
