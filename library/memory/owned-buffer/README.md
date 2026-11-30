# Owned byte buffer

Build a byte sequence you can move between operations and borrow for reading. Reserve capacity to extend the sequence without replacing its allocation.

## Contract guarantees

A successful append keeps the original bytes and adds exactly the bytes supplied. If they fit in the existing capacity, the allocation is reused. A failed append returns the original owner with its allocation, capacity, and contents intact.

A successful removal keeps the bytes on either side of the range in order and uses the same allocation and capacity. An invalid range returns the original owner unchanged. [Contract](owned_buffer.truss) · [Provider proof](inline/package.proof) · [Native case](tests/ranges/main.truss)
