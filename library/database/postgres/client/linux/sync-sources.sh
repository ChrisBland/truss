#!/bin/sh
set -eu

case "$#" in
    1) ;;
    *) printf 'usage: sh sync-sources.sh --check|--write\n' >&2; exit 2 ;;
esac
case "$1" in
    --check|--write) mode=$1 ;;
    *) printf 'usage: sh sync-sources.sh --check|--write\n' >&2; exit 2 ;;
esac

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
macos="$here/../macos"
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-postgres-source.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

cp "$macos/darwin_postgres.truss" "$work/linux_postgres.truss"
cp "$macos/package.truss" "$work/package.truss"

for file in linux_postgres.truss package.truss; do
    case "$mode" in
        --write) cp "$work/$file" "$here/$file" ;;
        --check)
            if ! cmp -s "$work/$file" "$here/$file"; then
                printf 'PostgreSQL Linux %s is stale. Run sync-sources.sh --write and refresh its pins.\n' "$file" >&2
                exit 1
            fi
            ;;
    esac
done
