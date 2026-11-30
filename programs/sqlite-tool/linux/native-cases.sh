#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf '%s\n' 'Usage: native-cases.sh BUNDLE_DIRECTORY IMAGE_NAME NEW_SCRATCH_DIRECTORY' >&2
    exit 2
fi

bundle=$1
image=$2
scratch=$3
mkdir "$scratch"
database="$scratch/entries.sqlite"

tool() {
    env -i "$bundle/ld-linux-aarch64.so.1" --inhibit-cache --library-path "$bundle" "$bundle/$image" "$@"
}

tool "$database" init
tool "$database" put "key's name" original
tool "$database" rollback "key's name" "discard this update"
tool "$database" get "key's name" > "$scratch/output"
printf '%s' original > "$scratch/expected"
cmp "$scratch/expected" "$scratch/output"

invalid=$(printf '\377')
status=0
tool "$database" put invalid "$invalid" > "$scratch/output" 2> "$scratch/error" || status=$?
test "$status" = 1
test ! -s "$scratch/output"
printf '%s\n' 'sqlite-tool: database operation or output failed' > "$scratch/expected"
cmp "$scratch/expected" "$scratch/error"

status=0
tool "$database" get invalid > "$scratch/output" 2> "$scratch/error" || status=$?
test "$status" = 3
test ! -s "$scratch/output"
test ! -s "$scratch/error"

status=0
tool "$database" invalid > "$scratch/output" 2> "$scratch/error" || status=$?
test "$status" = 2
test ! -s "$scratch/output"
printf '%s\n' 'Usage: sqlite-tool PATH init|get KEY|put KEY VALUE|rollback KEY VALUE' > "$scratch/expected"
cmp "$scratch/expected" "$scratch/error"

printf '%s\n' "$image passed commit, rollback, reopening, byte-exact output, and error cases"
