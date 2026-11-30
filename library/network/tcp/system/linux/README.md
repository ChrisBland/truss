# Linux TCP provider

Use the system TCP binding for static ARM64 Linux. The provider supplies IPv4 and IPv6 streams and uses the Linux monotonic clock for deadlines. A nonzero IPv6 scope refers to a Linux interface index.

The provider reports EOF, timeout, and host errors separately. Write shutdown leaves the receive half available, and buffered cancellation is observed before a socket call. The linked audit checks the socket and poll adapters under Linux descriptor, readiness, and transfer semantics. [Public contract](../../tcp.truss) · [Linux poll layout](https://codebrowser.dev/linux/linux/include/uapi/asm-generic/poll.h.html)
