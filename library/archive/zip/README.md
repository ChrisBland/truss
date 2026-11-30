# ZIP

Read classic single-volume ZIP archives in memory, with stored or DEFLATE-compressed members. Names are counted bytes. This package can also write a single stored member. Use ZIP64 for extended sizes or the archive writer to create multi-member ZIPs. [ZIP64 reader](zip64/README.md) · [ZIP writer](writer/README.md)

## Contract guarantees

A directory cursor advances one entry at a time within the same immutable archive. Reaching the end establishes that the declared entry count and directory extent agree. Accepted entries expose bounded name and payload spans, with payloads ending before the directory.

Use a decoded prefix only after success. The decoder checks the advertised size and CRC, and the contract proves that a stored member’s output is exactly its original payload. A short destination stays untouched. A CRC or decode failure can leave an unverified prefix and preserves the suffix beyond the advertised size.

The stored writer reports the exact archive size and preserves the destination on rejection.

Complete decoded-byte correspondence for DEFLATE and directory-wide disjointness of member spans remain open. The reader’s profile excludes encryption and data descriptors. [Public contract](zip.truss) · [DEFLATE scope](../../compress/deflate/README.md) · [Native and replay cases](package.tests)
