# Owning map

Keep a table of unsigned 64-bit keys and values. The linear and hash providers implement the same association contract. Each update hands back the table owner, so a caller can keep using it even if insertion fails.

## Contract guarantees

Lookup establishes either the unique value for a key or its absence. Inserting, replacing, or removing a key preserves every other association. A failed insertion or removal of a missing key preserves all bindings. The public lemmas let callers carry these facts from one update to the next.

[Contract](owning_map.truss) · [Binding and usage example](table.md) · [Linear proof](linear/package.proof) · [Hash proof](hash/package.proof)
