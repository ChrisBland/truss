# Variable-length integers

Encode 64-bit integers in a compact base-128 representation. The signed format maps nonnegative values to even codes and negative values to odd codes. The reader handles one value at a time, so a message can pack consecutive values without separate delimiters. It distinguishes incomplete input, overflow, and a noncanonical spelling. [Varint format](https://pkg.go.dev/encoding/binary#hdr-Varints)

## Contract guarantees

A successful operation consumes or writes between one and ten bytes within the supplied buffer. A short destination stays untouched. Native vectors check the exact representation and preservation of the output suffix on success. General proofs of those properties remain open.

[Contract](varint.truss) · [Native and replay cases](package.tests)

```sh
truss test library/encoding/varint
```
