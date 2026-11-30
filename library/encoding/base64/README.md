# Base64

Turn binary data into ASCII using the standard Base64 alphabet and padding. Decoding accepts canonical groups, including empty input, and rejects whitespace, incorrect padding, and nonzero pad bits. [RFC 4648](https://www.rfc-editor.org/rfc/rfc4648.html#section-4)

## Contract guarantees

Successful calls return a byte count bounded by the destination. Malformed input or insufficient space leaves the destination untouched. The published contract leaves the full successful byte sequence open. The native suite checks the bytes against standard vectors.

[Contract](base64.truss) · [Native and replay cases](package.tests)

```sh
suite=library/encoding/base64
truss test "$suite"
truss-bootstrap test "$suite"
```
