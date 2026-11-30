# TCP

Open IPv4 and IPv6 listeners and connections on ARM64 macOS and Linux. Use an absolute monotonic deadline for connection, acceptance, and transfers. Use the reactor to wait on several connections at once. [TCP reactor](reactor/README.md) · [Linux provider](system/linux/README.md)

## Contract guarantees

A connection attempt returns an owned stream even when it times out or fails. Inspect the status and close the owner on every path. Transfer results distinguish progress, EOF, timeout, and host failure.

The buffered receive contract confines writes to the reported prefix, up to 4,096 bytes. With zero progress, the entire destination stays untouched. Kernel readiness, timing, and transfer counts come from the host. [Public contract](tcp.truss) · [Counted network fixture](../../io/stream/native/tests/network-transport/README.md)
