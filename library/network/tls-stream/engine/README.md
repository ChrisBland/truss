# TLS receive publication

Copy received plaintext from the TLS engine's staging buffer into the application's destination. Keep the buffers disjoint, and supply the observed engine result and monotonic time.

## Contract guarantees

Before the deadline, a valid positive report copies exactly its plaintext prefix and preserves the destination suffix. Timeout, readiness, closure, failure, and malformed reports leave the entire destination unchanged. The result distinguishes a verified close notification from transport EOF before an authenticated close.

The backend supplies the initialized plaintext and close observation. The caller decides when to retire the session, including when a deadline expires after the backend has consumed data. [Contract](engine.truss) · [Package cases](package.tests)
