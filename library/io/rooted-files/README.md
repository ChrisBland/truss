# Rooted directories

Work below a trusted directory using its open descriptor. Pass one child name at a time to open, create, rename, or remove an entry. Child opens reject symlinks. The host can follow intermediate links while resolving the initial configured root. [Relative paths](path/README.md) · [Linux provider](system/linux/README.md)

## Contract guarantees

Directory and file opens return owners that must be closed, including on failure. An opened child has its own descriptor and can outlive its parent. The native providers keep a file descriptor usable after unlink.

Counted chunk reads acknowledge only the returned prefix, within the offered length and 4,096-byte cap. They preserve the suffix on progress and the entire destination on no progress. Advance the offset only by the returned count. Stable contents across calls require a stable underlying file.

Exclusive creation lets callers stage a file, then rename it within the held directory. Keep control of staging names in a directory other processes can write. Descriptor identity, symlink handling, and namespace changes rely on the selected host. [Contract](rooted_directories.truss) · [Read-after-unlink fixture](tests/stream-relay/relay.truss) · [Linux check](tests/stream-relay/check-linux.sh)

```sh
suite=library/io/rooted-files
truss test "$suite"
truss-bootstrap test "$suite"

fixture="$suite/tests/file-read"
truss build "$fixture" --output /tmp/truss-rooted-file
truss-bootstrap verify "$fixture" --host --image /tmp/truss-rooted-file
```
