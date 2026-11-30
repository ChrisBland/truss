# Structured logging

Format one log record as text or JSON, with a severity, message, and ordered typed fields. Both formats escape strings so that a message with delimiters or a newline still belongs to a single record. JSON uses an array of key/value pairs to preserve the position of repeated keys. An optional timestamp comes from a caller-supplied Unix second.

An info record with message `ready` and port 8080 looks like this.

| Format | Record before the final LF |
| --- | --- |
| Text | `level=info msg="ready" "port"=8080` |
| JSON | `{"level":"info","msg":"ready","fields":[["port",8080]]}` |

## Contract guarantees

Success returns a counted, LF-terminated prefix within the output and the 8,192-byte record limit, and preserves the suffix. A short buffer reports the size needed for the complete record. Every failure leaves the destination intact.

The provider accepts up to 32 fields. Native vectors check the complete emitted bytes. Deliver only the reported prefix to the chosen sink. [Contract](structured_log.truss) · [Tests](package.tests) · [Standard log streams](../sink/README.md)
