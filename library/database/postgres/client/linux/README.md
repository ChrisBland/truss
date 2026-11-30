# PostgreSQL on ARM64 Linux

This provider connects the shared SQL lifecycle to PostgreSQL over direct TLS 1.3. It uses the same target format, authentication, query limits, and transaction behavior as the Darwin binding. The approved native bundle supplies the TLS engine and the runtime libraries it loads. [Connection and query profile](../macos/README.md) · [Engine and loader profile](../../../../network/tls-stream/engine/backend/README.md)

To run the loopback PostgreSQL 18.1 check, point `TRUSS_RUSTLS_NATIVE_DIR` at the prepared engine, GCC runtime, libc, and loader. The runner verifies both compiler images against the pinned native closure. [Fixture runner](check.sh)

Maintain the shared protocol body in the Darwin source. After syncing a change to Linux, refresh the provider lock and proof and relock its consumers. [Shared provider source](../macos/darwin_postgres.truss)

```sh
sh library/database/postgres/client/linux/sync-sources.sh --write
sh library/database/postgres/client/linux/sync-sources.sh --check
```
