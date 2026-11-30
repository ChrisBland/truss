# Hexadecimal bytes

Represent binary data as two hexadecimal characters per byte. Encoding uses lowercase ASCII. Decoding accepts either case and distinguishes an odd length, an invalid digit, and insufficient output space. [Base16 format](https://www.rfc-editor.org/rfc/rfc4648.html#section-8)

## Contract guarantees

Success establishes the exact two-to-one size relationship. Each rejection leaves the destination untouched. An invalid-digit result gives an offset within the input. The individual digit conversions are checked, and the native suite checks every byte value. A proof connecting the entire successful output to the input remains open.

[Contract](hex.truss) · [Native and replay cases](package.tests)

```sh
truss test library/encoding/hex
```
