# PostgreSQL extended-query exchange

Track one PostgreSQL extended query from Parse through the ReadyForQuery that follows Sync. This is where execution completion becomes a settled query result. An error can still arrive after CommandComplete, so wait for ReadyForQuery before acting on the final disposition.

## Contract guarantees

With the same limits and the returned state passed to each step, rows and columns stay within their budgets. Only a DataRow can advance the row count, by at most one, and only a RowDescription can change the column count. A transition to complete requires ReadyForQuery in a phase that expects it.

Pass complete backend payloads. Route asynchronous notices and notifications outside the exchange, and use the row and description packages to interpret those payloads. [Contract](postgres_exchange.truss) · [Backend messages](../messages/README.md) · [Descriptions](../description/README.md)
