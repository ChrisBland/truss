# Unsigned integers in text

Read and write unsigned 64-bit integers in decimal or hexadecimal ASCII. The parsers accept leading zeroes, and hexadecimal accepts either case. The formatters write the shortest spelling, using lowercase for hexadecimal. Signs, whitespace, and radix prefixes are outside this format.

## Contract guarantees

`scan_decimal_prefix` proves the exact value of the consumed digits and distinguishes a normal stop from the first digit that would overflow. `parse_hex_exact` proves the value of every accepted hexadecimal slice. The basic full-slice parsers expose bounds on invalid-byte and overflow offsets.

`format_canonical_decimal` proves the exact decimal spelling. Successful formatting preserves the bytes beyond the reported count. A short destination stays untouched. A 20-byte buffer always fits decimal and a 16-byte buffer always fits hexadecimal.

[Contract](numbers.truss) · [Native and replay cases](package.tests) · [Differential tests](tests/check.py)

```sh
truss test library/encoding/numbers
```
