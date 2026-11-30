# Byte regions on Linux

Reserve, grow, and release owned byte regions through the Linux provider. A successful reservation provides the requested extent. Growth preserves the requested prefix, and a failure that returns the original owner preserves the entire region. Releasing consumes the owner. [Memory contract](../../memory.truss)

The checked binding relies on Linux mappings being private, disjoint, writable, and zero-filled on success. A zero-size reservation needs no mapping. A mapping failure returns an empty owner, and a returning release failure traps.

Both compilers check the ARM64 binding and caller proof. The bootstrap also verifies the amd64 mapping and release instructions. The translated amd64 fixture covers ownership transfer, rejected extents, and cross-page growth. The oversized syscall failure still requires native amd64 execution. [Provider](linux_memory.truss)
