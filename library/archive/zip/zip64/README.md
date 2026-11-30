# ZIP64

Read classic or ZIP64 archives with stored or DEFLATE-compressed members. Use this reader when member sizes, offsets, or directory counts can exceed the classic ZIP fields. The profile is single-volume and unencrypted, with member sizes available in the headers.

## Contract guarantees

Directory iteration exposes bounded name and payload spans from the original archive. Reaching the end establishes that the count and extent agree. Keep the archive unchanged while using its cursors and entries.

Successful decoding checks the size and CRC. For a stored member, the contract proves the output bytes equal the archive payload. A short destination or invalid entry leaves the destination untouched. Data or CRC failure can modify the offered prefix and preserves bytes beyond the advertised size. Directory-wide entry nonoverlap and complete DEFLATE byte correspondence remain open. [Public contract](zip64.truss) · [DEFLATE scope](../../../compress/deflate/README.md) · [Rooted extraction](../extract/README.md)
