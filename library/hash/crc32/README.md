# CRC-32 and CRC-32C

Compute a rolling 32-bit checksum over bytes. Use IEEE CRC-32 for gzip and ZIP, or Castagnoli for CRC-32C. Start at zero and carry the returned checksum between chunks, keeping the polynomial fixed.

## Contract guarantees

An empty chunk leaves the checksum unchanged. For either named update, the same starting checksum and the same input bytes give the same result.

A checked fixture uses the shipping fold to prove that splitting input at any ordered, in-range cuts, including empty chunks, gives the same checksum as one pass. Exposing that result as a public contract and proving general correspondence with the polynomial definition remain open.

[Contract](crc32.truss) · [Partition fixture](tests/partition/main.truss) · [Native and replay cases](package.tests)

```sh
truss test library/hash/crc32
```

On arm64 macOS, run `sh library/hash/crc32/check-partition.sh truss-bootstrap truss` for the partition check.
