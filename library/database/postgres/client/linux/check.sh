#!/bin/sh
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
platform=linux
if [ "${1:-}" = --amd64 ]; then
    platform=linux-amd64
    shift
fi
exec sh "$here/../../check-lifecycle.sh" "$platform" "$@"
