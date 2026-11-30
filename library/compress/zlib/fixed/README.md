# Fixed-Huffman zlib encoding

Compress a complete input into a zlib stream with a 32 KiB history window and no preset dictionary. Use this encoder to produce compressed zlib output for a receiver that expects the wrapper and Adler-32 trailer.

## Contract guarantees

Success reports the exact stream size and establishes its canonical header. Give the destination room for the compressed stream plus six bytes of framing. Insufficient scratch or destination space leaves the destination untouched.

Native reference cases independently decode the compressed result. [Public contract](zlib_fixed.truss) · [Native cases](package.tests)
