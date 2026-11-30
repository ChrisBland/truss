# PostgreSQL backend messages

Interpret the payload of a complete PostgreSQL backend frame. Use this package to tell whether the session is idle, in a transaction, or in a failed transaction, and to locate error fields and row values in the original bytes. Column types and formats come from the matching row description.

## Contract guarantees

The reported transaction state matches the wire byte. An error field’s span ends at its first NUL, fits the caller’s value budget, and gives the next cursor. Row traversal keeps the advertised column count and value spans within their bounds. A SQL NULL and an empty value produce distinct results.

The inline provider checks exact consumption of the entire DataRow payload. [Contract](postgres_messages.truss) · [Tests](package.tests)
