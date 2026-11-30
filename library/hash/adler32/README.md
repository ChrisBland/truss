# Adler-32

Compute the Adler-32 checksum used by zlib. Start with checksum `1` and pass the returned value to the next update when input arrives in chunks. [Adler-32 definition](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2)

## Contract guarantees

An empty chunk leaves the checksum unchanged. Updates read the supplied bytes and terminate. Native tests check exact values against independently generated zlib vectors, including a split input.

[Contract](adler32.truss) · [Native and replay cases](package.tests)

```sh
truss test library/hash/adler32
```
