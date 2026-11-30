# Archived compatibility fixtures

Produce these artifacts using revision `0e4105cc4f464805561593c9569af2f2b427209e` on `aarch64-apple-darwin`. The earlier integration harness records how these fixed inputs were checked. [Archived harness](https://github.com/finiteloop/truss/blob/ddf4e54c04c1d0335c332ed24dcadc2d29b20fa4/bootstrap/tests/compatibility.rs)

- `bounded-arena/` is the original experiment with its version 2 source lock.
- `frame-check/` retains the archived frame-check package, dependencies, and version 1 source lock. The caller also checks `add` so that its portable evidence contains an affine certificate.
- `evidence/portable-frame.proof` stores the exact version 1 caller evidence as hexadecimal text. The reconstructed bytes have approved SHA-256 `e149a6f1cd96f90510bf6c475981dc088f86ec1ee45d8db522f26d833202aa85`.
- `evidence/portable-frame.release` is the version 2 relocatable frame provider release. Its approved SHA-256 is `be55fa32fb0e6363885904183069e2741b3e384887abaa92800f8be64c271773`.
- `evidence/native.package.lock` is the version 1 native lock produced by approving that provider release for the frame-check caller.

From the pinned checkout, use `fixture` to point to this fixture directory. Produce fresh outputs in a temporary workspace and compare them with the archive.

```sh
work=$(mktemp -d)
cp -R "$fixture/frame-check" "$work/frame-check"
sh library/stage.sh compiler
cargo build --locked --offline --manifest-path bootstrap/Cargo.toml --bin truss
c0="$PWD/bootstrap/target/debug/truss"
c1="$work/truss-c1"
"$c0" build compiler -o "$c1"
"$c1" build "$work/frame-check" -o "$work/frame-image"
"$work/frame-image"
"$c0" prove-caller "$work/frame-check" -o "$work/portable-frame.proof"
"$c0" publish-provider "$work/frame-check" --image "$work/frame-image" \
    -o "$work/portable-frame.release"
"$c0" lock-providers "$work/frame-check" --artifact "$work/portable-frame.release" \
    --pin be55fa32fb0e6363885904183069e2741b3e384887abaa92800f8be64c271773
tail -n +2 "$fixture/evidence/portable-frame.proof" | xxd -r -p > "$work/expected-frame.proof"
cmp "$work/portable-frame.proof" "$work/expected-frame.proof"
cmp "$work/portable-frame.release" "$fixture/evidence/portable-frame.release"
cmp "$work/frame-check/package.lock" "$fixture/evidence/native.package.lock"
```
