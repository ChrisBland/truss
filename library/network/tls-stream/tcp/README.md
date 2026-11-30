# TCP-backed TLS streams

Bind this provider to run the TLS stream interface over nonblocking TCP. Each accepted socket gets its own TLS session and remains usable independently of the listener. On a terminal result the driver retires the socket and TLS engine together.

## Provider scope

The transport tracks readiness, deadlines, write retries, and plaintext delivery. The selected engine supplies TLS and peer authentication. Independent loopback peers exercise TLS 1.3, identity and trust rejection, ALPN, fragmented transfers, and the distinction between authenticated closure and truncation on ARM64 macOS and both Linux targets. [Stream contract](../tls_stream.truss) · [Engine boundary](../engine/backend/README.md) · [Interoperability cases](../tests/openssl/README.md)
