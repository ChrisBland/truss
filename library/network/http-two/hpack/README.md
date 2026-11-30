# HPACK integers and strings

Read the length and index encodings used in HTTP/2 header compression. Successful reads tell the caller where the encoded item ends so it can continue through the header block. [HPACK primitive representations](https://www.rfc-editor.org/rfc/rfc7541.html#section-5)

## Contract guarantees

A multi-byte integer ends at its first continuation byte with a clear high bit, within the input and encoding limit. Incomplete input, overlong encoding, and arithmetic overflow have distinct results. A successful string read identifies a bounded encoded span within the caller's limit. The Huffman flag comes from the original wire byte. The decoded length belongs to the next layer. [Contract](hpack.truss) · [Huffman decoding](huffman/README.md) · [Block decoder](block/README.md)
