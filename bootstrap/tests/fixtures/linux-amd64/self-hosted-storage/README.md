# Self-hosted amd64 typed heap storage

A Storage owner carries its mapped base, initialized element count, and
capacity. Checked core lowers allocation and release through the existing
audited map and unmap call sites. The emitter accepts the allocation error
literal's checked provenance lane and emits the literal's value. Integer
elements follow the counted view bounds and element widths.

Record and owned-element access guard the index before reading or writing
ascending word lanes. Record slices validate both endpoints and retain their
extent in elements. Transfers check available destination capacity before
copying the initialized prefix to the destination's first spare element.
Checked core updates the owner lengths after the copy. The implementation
relies on checked allocation extents and disjoint owned mappings.

```sh
sh bootstrap/tests/fixtures/linux-amd64/self-hosted-storage/check.sh \
    "$TRUSS_BOOTSTRAP" "$TRUSS_SELF_HOSTED" "$CACHED_AMD64_LINUX_IMAGE"
```

Run with Darwin ARM64-hosted compilers. The cached amd64 Linux image is
optional. The existing integer and flat-record Storage packages exercise
allocation, over-limit rejection, zero-capacity owners, multiword returns,
indexing, bounded slicing, full and empty results, transfer, pop and
release. The owned payload package adds `Storage<ByteRegion>`, including a
rejected initialization that returns the offered owner, a move through
another Storage, exact returned extent and bytes, and cleanup. C0 Darwin
with the published Darwin Memory provider supplies the independent nested
owner reference. The moved-owner source case checks rejection on both
compilers.

The matrix uses locked check, native build, and strict replay. The
independent Rust verifier checks both C0 amd64 reference images. Each
amd64 image also matches the two audited thunk byte sequences and contains
rel32 call targets for map and unmap. Runtime qualification should record
whether the Linux runner uses amd64 translation.
