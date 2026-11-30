# Scalar map

Associate integer keys with integer values. The linear and hash providers share the same contract. Keep the table's row and bucket owners together across updates.

## Contract guarantees

Exact lookup returns the first matching row and its value, or proves that the key is absent. An indexed probe can establish a hit. Use exact lookup when you need to establish absence.

Insertion establishes the requested association and preserves prior rows. Replacement preserves every other row. A failed insertion returns both original allocations and contents. Deletion can move the last row into the vacated slot.

The hash provider validates the row prefix when needed for exact lookup. Establishing the first match and absence directly from a rebuilt index remains open.

[Contract](scalar_map.truss) · [Integer key contract](../scalar-keys/scalar_keys.truss) · [Caller proof](tests/indexed/public-frame/fixture.truss)
