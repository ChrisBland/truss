# SQLite cleanup with a typed storage owner

The provider's scoped cleanup reads a record only when its owned storage has a live first cell. It finalizes any live SQLite statement and closes its database before releasing the storage. Both stages author and replay the same package evidence. The proof covers the returning source paths and typed storage ownership. It relies on the approved SQLite adapters receiving live handles disjoint from the Truss storage, returning a scalar status, and honoring their native close semantics.

The cross-compiler regression substitutes the scalar SQLite step call for the close call. Each stage rejects the changed operation and preserves the last published proof.
