# PostgreSQL SCRAM-SHA-256 credentials

Derive the proof a client sends and the signature it expects back from the server. Supply the prepared password, parsed challenge, and exact authentication transcript for this exchange. Treat the server as authenticated only after its verifier matches the expected signature.

## Contract guarantees

Derivation checks the caller’s budgets and preserves both destinations on failure. On success, it preserves the bytes after the encoded client proof and raw server signature. The verifier distinguishes a match, a mismatch, and malformed input.

The provider proof checks every byte of the decoded signature comparison, including exact equality on a match. A hardware timing audit and a proof of the full credential derivation remain open. Native tests check the composed credentials against the SCRAM-SHA-256 reference exchange. [Contract](postgres_scram_auth.truss) · [Tests](package.tests)
