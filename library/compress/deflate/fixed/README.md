# Fixed-Huffman DEFLATE

Compress a complete input into a deterministic raw DEFLATE stream with fixed Huffman codes. Use a gzip or zlib wrapper when the receiver expects framing and a checksum. [Gzip wrapper](../../gzip/fixed/README.md) · [Zlib wrapper](../../zlib/fixed/README.md)

## Contract guarantees

On success the reported output range contains exactly the encoded prefix from scratch. Bytes outside that range are preserved. Insufficient scratch or destination space leaves the destination untouched. An invalid destination range also preserves scratch.

For a one-shot call, a conservative capacity for both buffers is `ceil((9 * input.len + 10) / 8)` bytes. Smaller buffers can succeed when the compressed result fits. Native reference cases check format compatibility. [Public contract](fixed.truss) · [Native cases](package.tests)
