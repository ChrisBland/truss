# Darwin UDP provider

The system UDP binding opens nonblocking IPv4 and IPv6 sockets on ARM64 macOS. Each receive consumes at most one datagram. If the destination is short, the provider reports truncation and the next receive starts with the next datagram.

The linked audit bounds the payload and sender-address views passed to the kernel. The provider relies on Darwin for the copied count, source address, and truncation flag. [Public contract](../../udp.truss) · [Native cases](../../package.tests) · [Darwin receive semantics](https://developer.apple.com/library/archive/documentation/System/Conceptual/ManPages_iPhoneOS/man2/recv.2.html)
