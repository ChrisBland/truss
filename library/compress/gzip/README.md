# Gzip members

Read a gzip member from a buffer or write a deterministic member using stored DEFLATE. The reader handles optional name, comment, and extra fields within a caller-set header limit. Use the reported input extent to continue through concatenated members. [Gzip format](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1)

## Contract guarantees

The reader publishes decoded bytes only after the CRC-32 and decoded size match the trailer. Success reports bounded input and output extents. Any error leaves the destination untouched, though scratch may hold provisional bytes.

The stored writer reports the exact size of the member. If the destination is too short, it stays unchanged. For streams that exceed the available buffer, use the incremental reader or writer. [Public contract](gzip.truss) · [Incremental reader](reader/README.md) · [Incremental writer](writer/README.md)
