# Owned UTF-8 strings

Keep UTF-8 text in an owned value independent of its input buffer. Read scalars or copy ranges by byte offset. Copies start and end at scalar boundaries. Equality compares the encoded bytes, so canonically equivalent spellings can remain distinct.

## Contract guarantees

Construction establishes the byte length of the new owner. A failed or empty append returns the original text. Scalar iteration returns a valid scalar and advances one to four bytes on success. A rejected range copy leaves the destination untouched.

Provider proofs cover complete packed words and preservation across an append boundary. Native cases check exact readback. A public theorem connecting every byte of the owner to its construction and append inputs remains open.

[Contract](utf8_string.truss) · [Owned text example](tests/owned-text/main.truss) · [Whole-input round trip](../../encoding/utf8/tests/whole-input/main.truss)
