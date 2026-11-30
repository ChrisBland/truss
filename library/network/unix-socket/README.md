# Unix pathname stream sockets

Connect local processes through a stream socket with a filesystem path. Use an absolute path of at most 103 bytes in a stable directory. Closing a listener leaves the entry in place, so the caller owns pathname cleanup. [Rooted removal](../../io/rooted-files/README.md)

## Contract guarantees

Accept, connect, and transfer calls use a caller-supplied monotonic deadline. A successful receive publishes a bounded prefix and preserves the suffix. EOF, timeout, and failure leave the destination untouched. Write shutdown leaves the stream available for reads and close.

A reactor owns the listener and up to two accepted streams. The provider checks a readiness token’s slot and generation before using a stream, and retirement invalidates the token before attempting descriptor close. The linked checks depend on kernel pathname, descriptor, readiness, and transfer semantics. [Public contract](unix_socket.truss) · [Darwin and Linux checks](check.sh)
