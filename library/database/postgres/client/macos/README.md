# PostgreSQL on Darwin

Use this SQL provider when the server accepts direct TLS 1.3 and SCRAM-SHA-256. The driver connects to a numeric IPv4 address, verifies the configured DNS identity and trust anchors, requires the `postgresql` ALPN, and publishes a connection only after authentication and an idle response. [TLS stream](../../../../network/tls-stream/README.md)

Pass `Sql.open` six LF-terminated fields followed by a counted password. Keep this configuration private.

| Field | Admitted value |
| --- | --- |
| Endpoint | Bare numeric IPv4 address, at most 15 bytes |
| Port | Decimal from 1 to 65535 |
| Identity | Expected certificate DNS name, 1 to 253 bytes |
| Trust anchors | Absolute path to a local CA PEM file, at most 1023 bytes |
| User | 1 to 63 printable ASCII bytes |
| Database | 1 to 63 printable ASCII bytes |
| Password | 1 to 256 bytes after the sixth LF, including any later LF |

## Query and transaction profile

The driver admits one counted statement of up to 512 bytes, beginning with `SELECT `, `INSERT `, `UPDATE `, or `DELETE `. The server checks the single-statement parse. Supply at most one `bigint` or `text` parameter separately from the SQL. The driver copies NULL, signed integers, and UTF-8 text up to eight bytes.

A validated row exposes up to 16 binary columns. The driver widens `smallint`, `integer`, and `bigint` to `Int64`. It accepts `text`, `varchar`, and `character` as valid UTF-8 without NUL, and `bytea` preserves arbitrary bytes. Each text or blob cell is limited to 512 bytes, total row payload to 1,024 bytes, and each incoming frame to 4,096 bytes. NULL and empty values are distinct. A standalone statement can return one row. In a transaction, each step resumes the portal and replaces the previous row until completion or explicit finish.

The driver uses confirmed completion and transaction status to distinguish rejection from an unknown outcome. A lost COMMIT response retires the session and leaves the transaction unresolved. For cancellation, the driver can send the saved protocol 3.0 session key over a new connection with the same verified server identity. Read the outcome on the original connection. The backend I/O deadline is ten seconds.

The source receipts cover the shared SQL lifecycle and checked row storage. Live fixtures cover server behavior, including copied bindings, row replacement, transaction outcomes, and authentication failures. [SQL contract](../../../sql/sql.truss) · [Lifecycle fixture](tests/lifecycle/main.truss) · [Fixture runner](check.sh)
