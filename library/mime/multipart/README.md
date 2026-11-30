# MIME multipart framing

Split a MIME multipart body into header blocks and binary payload ranges as bytes arrive. Extract the boundary from Content-Type, then check an opening delimiter at the start of the entity. Duplicate boundary parameters are rejected. Set the header and body budgets in the caller and apply your own part-header and epilogue policy. [MIME multipart syntax](https://www.rfc-editor.org/rfc/rfc2046.html#section-5.1.1)

## Contract guarantees

A reported data prefix makes positive progress within the remaining body budget. Ready header blocks identify the exact blank-line framing. A delimiter that opens the next part proves the exact boundary and trailing CRLF. A closing delimiter proves the boundary and closing hyphens, and the scanner accepts a closing line at EOF. When a delimiter needs more bytes, keep the pending input and retry. A 94-byte window suffices for delimiter lookahead.

The provider proves the allowed padding bytes locally. An end-to-end proof excluding all earlier delimiter candidates from emitted payload, and a public proof of the exact padding extent, remain open.

[Contract](multipart.truss) · [Native and replay cases](package.tests)

```sh
truss test library/mime/multipart
```
