#!/bin/sh
set -eu

[ "$#" -eq 1 ] || { printf '%s\n' 'Usage: sh run.sh IMAGE_DIRECTORY' >&2; exit 2; }
images=$1
for stage in c0 c2; do
    status=0
    timeout 15 "$images/$stage-task" || status=$?
    if [ "$status" -ne 42 ]; then
        printf '%s task returned %s, expected 42\n' "$stage" "$status" >&2
        exit 1
    fi
    timeout 15 "$images/$stage-parallel"
    timeout 15 "$images/$stage-reclaim"
    for run in 1 2 3 4 5 6 7 8; do
        timeout 15 "$images/$stage-mutex"
        result=$(timeout 15 "$images/$stage-pipeline")
        [ "$result" = 'parallel pipeline verified both frames, backpressure, and cancellation' ]
    done
    printf '%s passed scoped tasks, parallel loans, channel reclamation, mutex transactions and the pipeline\n' "$stage"
done
