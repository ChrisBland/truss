# Self-hosted amd64 inline array copy

Checked core supplies the fixed byte extent, rounded frame-word width, and
the destination slot. The amd64 helper consumes the source view, clears the
destination lanes, and copies the exact array bytes from the low frame
address upward. The checked constructor supplies a distinct destination.
Clearing the full lane keeps the signed narrow array's padding canonical.

```sh
sh bootstrap/tests/fixtures/linux-amd64/self-hosted-inline-array/check.sh \
    "$TRUSS_BOOTSTRAP" "$TRUSS_SELF_HOSTED" "$CACHED_AMD64_LINUX_IMAGE"
```

The existing pinned inline-record-array fixture checks a 64-byte field
copied from a separate array, a signed six-byte field, and values on both
sides of the compact field. Both compilers check the source, build offline,
and replay. The Rust linker verifies its independent image. The fixture
also checks C2's emitted clear/copy byte sequences at both extents. A wrong
field extent must be rejected by both source checkers. With a cached image,
both executables run and return status 42 with empty streams.
