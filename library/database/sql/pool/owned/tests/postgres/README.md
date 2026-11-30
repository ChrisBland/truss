# Protected PostgreSQL pool fixture

Run the owned pool against a real PostgreSQL server with direct TLS and SCRAM. The fixture checks session isolation, stale lease rejection, rollback and reuse, typed portal rows, and session retirement after commit failure. An independent database session checks the durable rows. [Owned SQL pool](../../README.md)

A deferred constraint produces an explicit COMMIT rejection. A separate case loses the backend during COMMIT and leaves the outcome unknown. The TLS relay tests the other side of that uncertainty. It holds back the complete acknowledgment, waits for an independent session to observe the durable value, and then drops the client connection. The caller retires the session and rejects its old lease. A fresh connection sees the committed value.

```sh
sh library/database/sql/pool/owned/tests/postgres/check.sh darwin /path/to/truss-c0 /path/to/truss-c2
sh library/database/sql/pool/owned/tests/postgres/check.sh linux /path/to/truss-c0 /path/to/truss-c2
```

Use the preloaded ARM64 builder and PostgreSQL 18.1 images from the lifecycle runner. Set `TRUSS_RUSTLS_NATIVE_DIR` to the approved engine directory. The runner defaults to the `desktop-linux` Docker context, uses loopback only, and generates disposable certificates. The Darwin relay defaults to OpenSSL in `/opt/homebrew/Cellar/openssl@3/3.6.3`. Set `TRUSS_OPENSSL_PREFIX` to select a different installation. [Lifecycle runner](../../../../../postgres/check-lifecycle.sh) · [Engine staging](../../../../../../network/tls-stream/engine/backend/README.md)

Pass `--proof-only` before the platform to replay with staged local dependencies without starting PostgreSQL.
