# HPACK block decoding

Decode HTTP/2 fields while maintaining the dynamic table for one connection direction. Complete each field block in wire order and reuse the same table for the next block. The caller assembles HEADERS and CONTINUATION payloads and validates the resulting HTTP fields.

## Contract guarantees

A decoded field occupies a bounded name and value span, with a never-indexed flag tied to the wire instruction. An insertion that retains the field stores exactly the returned name and value at the newest entry. Other field instructions preserve the table. A failed decode preserves the table and its state. The output may contain a partial field.

A public relation from every decoded field to its exact wire or table source remains open, including static lookups and Huffman strings. [Contract](hpack_block.truss) · [Package cases](package.tests)
