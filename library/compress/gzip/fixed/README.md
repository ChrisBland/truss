# Fixed-Huffman gzip encoding

Compress a complete input into one deterministic gzip member. Use this encoder when gzip framing is required and stored blocks would leave the payload uncompressed. [Stored gzip and decoding](../README.md)

## Contract guarantees

Success reports the size of the complete member and establishes its canonical header. The destination needs room for the compressed stream plus 18 bytes of framing. A short destination or insufficient compression scratch leaves the destination untouched.

The provider writes the CRC-32 and original size in the trailer. Independent decoding checks the packed result. [Public contract](gzip_fixed.truss) · [Native cases](package.tests)
