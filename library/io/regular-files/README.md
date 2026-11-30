# Regular files

Read one regular file through observed EOF into a bounded buffer. The Linux provider accepts a nonempty NUL-terminated path, refuses a symlink in the last path component, and checks the opened descriptor’s kind.

## Contract guarantees

The successful byte count fits within the destination. A limit or failure can leave a partial prefix in the buffer. The provider can detect the limit from the initially observed length or by probing after the output fills.

Concurrent writes can change the observed bytes or EOF. The host supplies descriptor identity, file metadata, and transfer behavior. The system provider supports static ARM64 Linux and bootstrap Linux amd64. [Contract](regular_files.truss)
