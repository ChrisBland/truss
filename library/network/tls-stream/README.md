# TLS stream lifecycle

Open a TLS 1.3 connection, advance its handshake as the socket becomes ready, and exchange application bytes after authentication. The TCP provider dials a numeric address, verifies a separately supplied DNS identity against explicit PEM trust roots, and requires any requested ALPN protocol to be negotiated. Use the scripted provider to exercise the same interface with deterministic outcomes.

## Contract guarantees

A handshake can report authentication only before its deadline. Finishing consumes the handshake. Only an authenticated handshake yields an open session, and the caller owns the returned session even on failure. A readiness result identifies requested events or a terminal condition. The next TLS operation classifies the terminal condition.

Transfers may make short progress. A receive writes only its reported prefix and preserves the entire destination on a result without progress. A peer's authenticated close is distinct from transport truncation. After a suspended write, retry the exact retained prefix of up to 4 KiB or close the session. The live provider defers further reads while that write is pending.

The engine supplies cryptography and identity verification. The transport supplies socket readiness and clock readings. [Contract](tls_stream.truss) · [TCP provider](tcp/README.md) · [Engine boundary](engine/backend/README.md) · [Interoperability cases](tests/openssl/README.md)
