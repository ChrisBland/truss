# HPACK header-block instructions

Identify the next instruction in an HPACK block. An instruction can refer to an indexed field, change the table limit, or supply a literal whose indexing policy and encoded strings guide the decoder. [HPACK binary format](https://www.rfc-editor.org/rfc/rfc7541.html#section-6)

## Contract guarantees

Each successful instruction class matches its wire tag, advances within the input, and gives bounded spans for any literal name and value. A referenced field has a nonzero index. The caller handles table changes and decoded-byte limits. [Contract](hpack_representation.truss) · [Block decoder](../block/README.md)
