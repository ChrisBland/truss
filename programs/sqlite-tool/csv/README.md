# Counted CSV and SQLite round trip

This Truss fixture imports a headerless two-field CSV record into a file-backed SQLite database through the shared `Sql` contract. The first field is a signed 64-bit decimal integer with zero fractional digits and at most 20 decoded bytes. The second is UTF-8 text with at most 32 decoded bytes and no NUL. An empty label is valid. Each import takes at most eight records. The fixture passes the integer and text to separate bind operations on a fixed insert statement.

The input fixture exposes up to three bytes at a time from a stable caller-owned slice with one spare byte for the EOF offer. The [counted CSV reader](../../../library/encoding/csv/stream/README.md) parses the committed prefix and decodes the escaped values through the CSV codec. The caller opens a transaction for each import and commits only after the reader reaches EOF. Syntax errors, oversized fields, and invalid integers each trigger a rollback after an earlier row has already been inserted in that batch.

After closing and reopening, the fixture selects typed rows in integer key order and emits each field through the counted CSV writer. The output sink accepts one byte per attempt from the writer's pending span. It compares the full export against independent expected bytes, including a negative integer, a text value containing an apostrophe, comma, doubled quote and newline, an empty label, and CRLF delimiters. The exact comparison also detects any rows that leaked from the rejected batches. The counted source and sink are deterministic in-memory fixture endpoints. The SQLite database is a real file opened and closed separately for schema creation, each transaction, and export.

Run with both ARM64 Darwin toolchains. Supply the pinned ARM64 SQLite libraries and a locally cached ARM64 image ID to run the same source on ARM64 Linux as well.

```sh
sh programs/sqlite-tool/csv/check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED
sh programs/sqlite-tool/csv/check.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED APPROVED_SQLITE_LIBRARIES LOCAL_ARM64_IMAGE_ID
```

The runner stages the exact library releases and the existing shared SQL driver helpers. Each image gets a fresh writable directory. The Darwin check retains and replays the caller receipts. On Linux the bootstrap verifies the linked image against the [local native lock](linux/package.linux-native.lock), and the self-hosted stage emits a private qualification image for the same locked caller. Docker runs the two Linux images with networking disabled and the approved bundle mounted read-only. [SQLite native profile and premises](../../../CONTRIBUTING.md#scoped-linux-sqlite-linking)

Source checks cover buffer and cursor bounds, fixed schema parsing calls, and connection ownership. The runtime cases check copy, bind, rollback, reopen, and byte-level CSV composition under the host SQLite and filesystem guarantees. The fixture uses clean close and reopen as its durability boundary.
