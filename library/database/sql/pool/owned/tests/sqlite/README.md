# Opaque SQLite pool lifecycle and dispatch

Run the published SQLite pool through checkout, typed binds, row access, rollback, and reuse. The fixture mutates a binding buffer after the bind and checks that SQLite kept the original bytes. Rejection cases exercise the ownership boundary, including reusing a moved statement or returning a dirty lease as clean. [Owned SQL pool](../../README.md)

Both compilers replay the Darwin and Linux provider evidence under the pinned SQLite handle and transfer premises. Slot admission is serialized by the caller. The Linux runner also uses the approved shared SQLite bundle and a cached ARM64 image.

```sh
sh library/database/sql/pool/owned/tests/sqlite/check.sh /path/to/truss-bootstrap /path/to/truss
sh library/database/sql/pool/owned/tests/sqlite/check.sh /path/to/truss-bootstrap /path/to/truss /path/to/approved-sqlite-bundle "$local_arm64_image_id"
```
