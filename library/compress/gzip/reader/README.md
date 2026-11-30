# Incremental gzip reader

Decode a gzip member from fragments without keeping the full compressed input in memory. Output arrives before the checksum and size can be checked. Keep it provisional until the reader verifies the member’s trailer.

## Contract guarantees

Each provisional result gives bounded input and output counts. A verified result consumes exactly the eight-byte trailer. Commit provisional output only after verification and discard it on rejection or truncation. EOF while the reader needs more input is truncation.

Keep the decoder and its history and Huffman tables together between calls, and retain unconsumed input. A rejection retires the member until reset. [Public contract and workspace requirements](reader.truss) · [Native and replay cases](package.tests)
