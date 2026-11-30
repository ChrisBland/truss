# PostgreSQL wire framing

Find the next backend frame in a byte stream or write the startup packet for a PostgreSQL 3.0 session. A complete frame identifies the exact payload to pass to a message parser and the offset where the next frame begins.

## Contract guarantees

The parsed frame type and length come from the wire header. Results distinguish incomplete input, an invalid length, and a payload over the caller’s budget. A successful startup write fits its budget, copies the supplied NUL-free user and database names, and preserves the output suffix. Rejection leaves the destination intact.

Native vectors check the entire startup packet. Composition of the proof for the fixed keys and terminators across both name copies remains open. [Contract](postgres_wire.truss) · [Tests](package.tests)
