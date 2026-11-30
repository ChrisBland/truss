# HPACK dynamic table

Store the recently indexed header fields shared by one direction of an HTTP/2 connection. The newest field uses index 62, and older fields follow in order. The table charges 32 bytes plus the lengths of each name and value, evicting the oldest entries to stay within the current size limit. [HPACK dynamic table](https://www.rfc-editor.org/rfc/rfc7541.html#section-2.3)

## Contract guarantees

A successful lookup returns bounded name and value spans derived from the selected entry's length fields. Insertion proves that the newest entry contains the exact supplied bytes and preserves storage beyond the new live extent. An entry too large for the table clears it logically without writing the buffer. Resize changes the live extent while preserving the storage bytes. Keep borrowed field spans only until the table changes.

The public proof relating every wire index to the full entry sequence, and exact survivor bytes and maximal retention after an overlapping move, remain open. [Contract](hpack_dynamic_table.truss) · [Package cases](package.tests)
