# HPACK Huffman decoding

Expand a Huffman-coded HTTP/2 header string into caller-owned storage. The provider rejects the reserved EOS symbol and illegal final padding. Size the destination to the decoded-byte budget and discard the partial prefix after a decoding failure. [HPACK string literals](https://www.rfc-editor.org/rfc/rfc7541.html#section-5.2)

## Contract guarantees

Every result reports a count within the destination. A capacity failure means the destination is full. Independent native vectors check exact octet values against the HPACK codebook. Exact correspondence to the codebook remains outside the public contract. [Contract](hpack_huffman.truss) · [Package cases](package.tests)
