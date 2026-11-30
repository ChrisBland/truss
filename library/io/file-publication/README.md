# File publication

Replace a destination with a complete file on Linux. The provider stages the new bytes beside the destination and renames the staging file only after the write and close succeed. The filesystem makes that replacement atomic. Crash durability needs a separate synchronization protocol.

## Contract guarantees

The destination parent must exist and the caller must control the staging names until publication or cleanup. An occupied staging name stays intact. Rejection after staging triggers cleanup, and a failed cleanup has its own result. Directory creation accepts an existing path only when it can open and close it as a directory.

The checked provider bounds the path and each write. Atomic replacement, exclusive creation, and mode changes rely on Linux and the filesystem. The system provider supports static ARM64 Linux and bootstrap Linux amd64. [Contract](file_publication.truss)
