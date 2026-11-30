# Owned SQL pool sessions

Carry a live SQL connection through pool checkout, work, and return without losing track of its lifetime. SQLite and PostgreSQL providers use the same ownership model. The separate slot package tracks which borrower may return a connection. [Slot transitions](../README.md) · [PostgreSQL target configuration](../../../postgres/client/macos/README.md)

## Contract guarantees

A clean lease can return to the pool. Starting a transaction consumes it and gives the caller a dirty lease, which has no clean-return operation. After a successful commit or rollback the provider returns a parked session. A confirmed reset failure and an unknown transaction outcome both retire the session. If the outcome is unknown, establish its effects before retrying.

A ready row carries the fact needed to read its columns. Resuming consumes that row, so it cannot be read after the next step. Cancellation preserves the row cursor for retry, and exhaustion gives back the dirty lease. The selected driver supplies the admitted row types, parameter syntax, and size limits. [Contract](owned_pool.truss)

The scripted tests model successful and uncertain commits. The SQLite and PostgreSQL fixtures check the same ownership flow against their real drivers, including a PostgreSQL commit that takes effect before its acknowledgment is lost. [SQLite fixture](tests/sqlite/README.md) · [PostgreSQL fixture](tests/postgres/README.md)
