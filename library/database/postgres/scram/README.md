# PostgreSQL SCRAM messages

Read a SCRAM mechanism name or server challenge carried by PostgreSQL SASL. Keep the original challenge bytes for the authentication transcript. The parser gives the caller the spans needed to derive the response and check the server verifier.

## Contract guarantees

An accepted challenge extends the exact client nonce, returns a salt span within the caller’s encoded-byte budget, and supplies a positive iteration count within the work limit. The final-message parser distinguishes a server error from a verifier and gives an exact 44-byte verifier span on success.

Use the [credential package](../scram-auth/README.md) to derive and verify the signature. The inline parser’s grammar and Base64 syntax are covered by native vectors. [Contract](postgres_scram.truss) · [Tests](package.tests)
