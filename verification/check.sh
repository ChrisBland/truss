#!/bin/sh
set -eu

usage() {
    printf 'usage: sh verification/check.sh [clear-span-model-plan] [--model-plan PATH | --fingerprint PATH | --read-views PATH | --publish-vacancy PATH | --portable-prefix-loop PATH | --portable-shifted-store PATH] ...\n' >&2
    exit 2
}

invocation_dir=$(pwd)
shifted_fill_plan=
if [ "$#" -gt 0 ]; then
    case "$1" in
        --*) ;;
        *) shifted_fill_plan=$1; shift ;;
    esac
fi
cd "$(dirname "$0")"
proof_output=$(mktemp -d "${TMPDIR:-/tmp}/truss-lean.XXXXXX")
trap 'rm -rf "$proof_output"' EXIT
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$proof_output"

for module in \
    AffineReplay ProofInteger RankedLemmas BranchFacts OwnershipJoin ReplayArena ReplayCanonical ReplayReferences ReplayWire CacheStep \
    TypedCore CompositionalLogic PortableLogic CompositionalProgram PortableProgram PortablePrefixLoop SequentialConditions \
    TypedCoreExamples SequentialFingerprint SequentialReadViews SequentialModelWire TypedCoreProjection \
    PrefixCoverage ReturnedStoragePrefix PortableStorage SequenceVersions RelativePrefix \
    NativeWord ByteMatchingPrefix LexRank ProbeIndex ByteOrder Sha256Stream Spsc Mutex
do
    "${LEAN:-lean}" --trust=0 -DwarningAsError=true \
        -o "$proof_output/$module.olean" "$module.lean"
done

check_model_plan() {
    profile=$1
    case "$2" in
        /*) plan=$2 ;;
        *) plan="$invocation_dir/$2" ;;
    esac
    if [ "$profile" = --model-plan ]; then
        "${LEAN:-lean}" --trust=0 -DwarningAsError=true --run SequentialModelWire.lean "$plan"
    else
        "${LEAN:-lean}" --trust=0 -DwarningAsError=true --run SequentialModelWire.lean "$profile" "$plan"
    fi
}

if [ -n "$shifted_fill_plan" ]; then check_model_plan --clear-span "$shifted_fill_plan"; fi
while [ "$#" -gt 0 ]; do
    [ "$#" -ge 2 ] || usage
    case "$1" in
        --model-plan | --clear-span | --fingerprint | --read-views | --publish-vacancy | --portable-prefix-loop | --portable-shifted-store)
            check_model_plan "$1" "$2" ;;
        *) usage ;;
    esac
    shift 2
done

"${LEAN:-lean}" --trust=0 -DwarningAsError=true --run CacheStep.lean > "$proof_output/cache-step.model"
cmp cache-step.model "$proof_output/cache-step.model"
"${LEAN:-lean}" --trust=0 -DwarningAsError=true --run TypedCoreProjection.lean > "$proof_output/clear-words.model"
cmp clear-words.model "$proof_output/clear-words.model"
"${LEAN:-lean}" --trust=0 -DwarningAsError=true --run Sha256Stream.lean > "$proof_output/sha256-stream.model"
cmp sha256-stream.model "$proof_output/sha256-stream.model"
"${LEAN:-lean}" --trust=0 -DwarningAsError=true --run ByteOrder.lean > "$proof_output/byte-order.model"
cmp byte-order.model "$proof_output/byte-order.model"
"${LEAN:-lean}" --trust=0 -DwarningAsError=true --run Sha256Stream.lean --rounds-profile > "$proof_output/sha256-rounds.model"
cmp sha256-rounds.model "$proof_output/sha256-rounds.model"
"${LEAN:-lean}" --trust=0 -DwarningAsError=true --run Sha256Stream.lean --schedule-profile > "$proof_output/sha256-schedule.model"
cmp sha256-schedule.model "$proof_output/sha256-schedule.model"
"${LEAN:-lean}" --trust=0 -DwarningAsError=true --run Sha256Stream.lean --finish-profile > "$proof_output/sha256-finish.model"
cmp sha256-finish.model "$proof_output/sha256-finish.model"
"${LEAN:-lean}" --trust=0 -DwarningAsError=true --run Sha256Stream.lean --update-profile > "$proof_output/sha256-update.model"
cmp sha256-update.model "$proof_output/sha256-update.model"
