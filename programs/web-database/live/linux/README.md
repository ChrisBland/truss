# Live HTTPS and PostgreSQL on Linux

The shared app uses the TCP TLS reactor and PostgreSQL client with the
approved Rustls engine. It authenticates HTTPS and PostgreSQL with
separate trust roots. [Shared application behavior](../README.md) · [Rustls engine and staging](../../../../library/network/tls-stream/engine/backend/README.md)

Supply both compiler binaries and the engine directory for the target.
The published native lock pins the engine, libgcc, glibc, loader, and
application package lock. The runner checks the staged bundle against
that lock, builds sealed images with both compilers, and replays the
self-hosted image through the bootstrap verifier. It also checks the
ELF interpreter, sibling engine dependency, RELRO, and the three
engine relocations.

## ARM64

```sh
TMPDIR=/tmp sh programs/web-database/live/linux/check.sh \
    /path/to/truss-bootstrap /path/to/truss /path/to/approved-arm64-engine
```

## amd64

On an ARM64 Docker host the amd64 runtime needs x86 translation.

```sh
TMPDIR=/tmp sh programs/web-database/live/linux/check.sh --amd64 \
    /path/to/truss-bootstrap /path/to/truss /path/to/approved-amd64-engine
```

The runner uses cached ARM64 PostgreSQL and test-runner images with
pulls disabled. It creates separate certificates for HTTPS and
PostgreSQL and runs both programs in the PostgreSQL container's isolated
loopback namespace through the pinned loader. The tests cover the HTTPS
routes, fragmented input, limits, database rejection, confirmed and
interrupted COMMIT failures, restart, independent progress with a stalled
HTTPS request or blocked COMMIT, cancellation after an abrupt peer close,
reuse of the same idle PostgreSQL PID across TLS slots, retirement of the
canceled backend, two-peer shutdown, and structured stderr outcomes.
Stock `psql` checks the committed value after restart. Set
`TRUSS_DOCKER_CONTEXT` to select a local Docker context.
