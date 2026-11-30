# Strict UTF-8

Validate UTF-8, read one scalar at a byte offset, or encode a scalar into a counted buffer. Strict UTF-8 excludes overlong forms, surrogates, and code points above U+10FFFF.

## Contract guarantees

A successful scalar read establishes the exact Unicode value and the next byte offset. Rejection of malformed or truncated input leaves the offset at the start of the rejected scalar. The width-specific writers prove exact spellings for multibyte scalars. The general encoder preserves the destination on failure.

The public coverage model describes what it means for every byte to belong to a complete scalar. A checked traversal proves whole-input coverage by composing scalar reads. Publishing that coverage in the shipping `validate` result and proving validity across arbitrary streaming offers remain open.

[Contract](utf8.truss) · [Checked traversal](tests/whole-input/validation.truss) · [Streaming scalar proof](tests/whole-input/stream-proof.truss) · [Streaming UTF-8](../streaming-utf8/README.md)
