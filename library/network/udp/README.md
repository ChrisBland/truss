# UDP datagrams

Send and receive individual IPv4 or IPv6 datagrams through a nonblocking socket. The receiver identifies the sender and reports when a datagram exceeded the offered buffer. An empty payload is a valid datagram. A successful send means the local kernel accepted it.

## Contract guarantees

A receive reports at most one datagram, with a copied count bounded by the destination and a typed sender endpoint. A truncation report means the rest of that datagram was discarded. A zero-length offer can distinguish an empty datagram from a discarded nonempty one.

Close consumes the socket owner. The provider depends on the kernel’s payload counts, sender address, and truncation flag. [Public contract](udp.truss) · [Darwin provider](system/macos/README.md) · [Linux loopback check](check-linux.sh)
