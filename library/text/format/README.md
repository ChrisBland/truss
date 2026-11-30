# Counted text formatting

Build a UTF-8 message in a caller-owned buffer. Append UTF-8 bytes, Unicode scalars, or decimal integers and keep the returned byte cursor for the next append. The cursor gives the message extent without relying on a terminator, so embedded NULs are allowed.

## Contract guarantees

Each successful append returns the next cursor within the buffer and preserves the bytes on either side of the written range. A UTF-8 append proves the exact copy, and a scalar append establishes its encoded width. Rejected appends leave the entire destination untouched. In a sequence of appends, each successful write stays committed if a later one fails.

[Contract](text_format.truss) · [Native and replay cases](package.tests)
