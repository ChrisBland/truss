# 13. Reusing proofs and checking executables

In the [frame project](02-binary-frame.md), the caller proves that a successful read supplies enough bytes for the header. The proof uses a promise about `FrameLength.read`. You can replace the provider with a different implementation of that promise, then check the replacement and the original caller evidence together.

## What each package owns

| Package | Claim |
| --- | --- |
| `net/frame-length` | `FrameLength.read` specifies the result for complete and truncated headers. It declares the interface. |
| `net/big-endian-frame-length` | Its provider proves that reading the high byte first and combining both bytes satisfies `FrameLength`. |
| `net/alternate-frame-length` | Its provider proves the same contract with an implementation that reads the low byte first. |
| `frame-check` | Its caller establishes its proof obligations from the guarantees of `FrameLength.read`. |

The package proof standard puts each package's published evidence in `package.proof` alongside that package's source. The contract and provider authors may publish separately. The consumer's lock selects the exact packages. The consumer checks the provider's proof and its own calls, so the provider can spend time searching for a derivation once. [Package proof standard](../compiler/packages-and-evidence.md)

## Publish and check a package proof

The [checked store example](../../programs/checked-store) has three packages. The contract declares `Store.replace` and publishes a checked declaration inventory. The provider proves that it returns the old word at one index and only updates the other. The application selects that provider in its own manifest and pins both package snapshots and both proof files.

Run the application from the repository root. On Linux, first run `truss lock programs/checked-store` to create the native target lock. The compiler checks the pinned provider proof before checking the caller.

```sh
truss run programs/checked-store
```

You can verify the contract directly in its own package directory. The proof check reconstructs its typed signatures and the scopes of its `requires` and `ensures` clauses.

```sh
truss proof check programs/checked-store/packages/example/word-store/1.0.0
```

To work as the provider author, stage only the contract in a fresh local store. Copy the two provider source files into the authoring directory. This example uses the ordinary `package.lock`, which `lock --target aarch64-apple-darwin` creates on every host and the proof commands read by default. For a provider with variants, pass the target to `lock` and the proof commands at the public release root. `proof update` stores the proof in the selected private directory. [Author a provider with variants](07-packages-and-providers.md#select-a-provider-across-targets)

```sh
example=programs/checked-store/packages/example
author=$(mktemp -d)
mkdir -p "$author/packages/example"
cp "$example/inline-store/1.0.0/"*.truss "$author/"
cp -R "$example/word-store" "$author/packages/example/"
truss lock --target aarch64-apple-darwin "$author"
truss proof update "$author"
truss proof inspect "$author"
truss-bootstrap proof check "$author"
```

The inspection reports `InlineStore.replace`. Check in the generated text `package.proof` alongside the manifest, lock, and source. You can see the covered declarations and witness steps in a Git diff. During an edit, `truss check --target aarch64-apple-darwin "$author"` checks new work in the provider against the same lock. Once a consumer locks the new revision, an ordinary build requires its evidence. To see the producer reject an incorrect implementation, change the assignment from `words[other]` to `words[place]` and rerun `truss proof update`.

Packages can publish evidence for several operations in one file. For example, `InlineVec` publishes evidence for all five operations over `Storage<Element>` before any consumer declares its element type. The consumer checks the element's ownership and layout, then emits native code for it. The [standalone proof fixture](../../bootstrap/tests/fixtures/package-proof) also exercises `truss build --replay-only` against a published root proof. [InlineVec provider](../../library/collections/vec/inline)

## Reuse existing library proofs

The installed toolchain supplies the standard library releases with their published `package.proof` files. Ordinary `truss check`, `truss build`, and `truss test` read the evidence named by the consumer's lock, admit the dependency claims in dependency order, and check the caller's own uses of the contract. A missing or invalid pinned proof fails verification. The same package layout and commands apply to third-party releases.

When every selected provider ships evidence, `truss build --replay-only` can work from a fresh build directory. An application that needs extra witnesses for its own obligations can publish them in its own `package.proof`.

When an edit changes a package you own, `truss proof update` checks its current source and replaces stale evidence. A caller can then lock the revised release. When a package publishes a generic theorem, a new type argument uses that theorem under its stated premises. Truss checks the concrete type's membership and layout as part of specialization.

Standard-library releases ship their proofs with their sources. A release with variants includes the proof for each implementation. The contributor workflow uses the same commands as the example above. [Publish standard-library proofs](../../CONTRIBUTING.md#publish-standard-library-proofs)

## Replay a build's proof cache

Start with a fresh copy of the frame checker and build it with the self-hosted compiler.

```sh
work=$(mktemp -d)
frame="$work/frame-check"
mkdir "$frame"
cp programs/frame-check/main.truss programs/frame-check/package.truss programs/frame-check/package.lock "$frame/"
cp -R programs/frame-check/packages "$frame/"
truss build "$frame"
image="$frame/build/aarch64-apple-darwin/frame-check"
"$image"
truss check "$frame" --replay-only
```

A default build retains affine proof certificates in `build/aarch64-apple-darwin/.proof-cache` inside the package. The replay command checks those certificates against the current proof obligations. A certificate records steps the checker can replay to derive an arithmetic fact. A missing certificate or a failed replay makes `--replay-only` fail. After editing a proof, rerun the plain `truss build` command above to allow fresh proof search and refresh the cache. [Affine certificate replay](../compiler/proof-checker.md#affine-replay)

## Inspect a linked function

The independent verifier uses the approved package sources and lockfile to inspect the instructions of a supported function in a self-hosted build.

```sh
truss-bootstrap verify "$frame" --image "$image" --function payload_fits
```

Read the `scope` and `premises` lines together. This report covers the linked function's return or trap, memory bounds, effects, and final borrowed memory. The premises include a valid call, sufficient aligned stack, and a readable, initialized byte slice with representable addresses. The report also gives the executable, source, and lockfile digests. Each check concerns that exact build and its stated execution conditions.

The proof cache and the linked report answer different questions. Replay checks whether the source obligations follow from their premises. The linked check compares the selected machine code with the approved source behavior in its supported scope. A test run adds an observation for the input that actually ran.

## Reuse the caller proof after a provider swap

Export the caller evidence while the original provider is selected.

```sh
truss-bootstrap prove-caller "$frame" -o "$work/caller.proof"
caller_pin=$(shasum -a 256 "$work/caller.proof" | awk '{print $1}')
```

This file records evidence about the caller and the exact required contract snapshots. It is separate from the compiler's build cache. The binding identifies the provider that meets the contract, and the caller's proofs apply the contract's public promises.

The local store you copied contains a second provider. It reads the low byte first and adds it before the high-byte contribution. Both implementations satisfy the original `FrameLength` contract. [Alternative provider](../../programs/frame-check/packages/net/alternate-frame-length/1.0.0/alternate.truss)

Select the new provider in the copy of the manifest, lock it, and rebuild.

```sh
sed 's@net/big-endian-frame-length@net/alternate-frame-length@' \
    "$frame/package.truss" > "$work/package.truss"
mv "$work/package.truss" "$frame/package.truss"
truss lock "$frame"
truss build "$frame"
"$image"
```

The new lock selects `net/alternate-frame-length@1.0.0`. The caller still imports `FrameLength` and runs with the same frame. Its source and the required contract snapshot agree with the original caller proof.

Publish evidence for the new provider and check it against the rebuilt image using the original `caller.proof`.

```sh
truss-bootstrap publish-provider "$frame" --image "$image" \
    -o "$work/alternate.release"
provider_pin=$(shasum -a 256 "$work/alternate.release" | awk '{print $1}')
truss-bootstrap check-provider "$frame" \
    --artifact "$work/alternate.release" --pin "$provider_pin" \
    --caller-evidence "$work/caller.proof" --caller-pin "$caller_pin" \
    --image "$image"
```

The report says `replayed provider and caller evidence` and identifies the original caller pin and the newly approved provider pin. It checks the replacement against the contract and verifies the selected linked entry and its borrowed calls. Repeat the original `verify --function payload_fits` command to inspect just that function again.

Try changing payload byte `10` to `11` in the caller's `main.truss`. Rebuild and run the executable. The frame still passes, but repeating `check-provider` with the original caller proof fails because the source snapshot changed. The certificate applies to the exact caller and required contract snapshots.

The walkthrough takes pins from files you created. When receiving evidence from someone else, use independently approved pins to select the artifacts you intend to check. Provider releases can also be linked offline from a local mirror. [Offline provider releases](../compiler/packages-and-evidence.md#provider-releases)

---

← [Testing Truss programs](12-testing.md) · [Contents](README.md) · [Bytes, text, and streams](14-bytes-text-streams.md) →
