# 17. Capstone — Build a web database service

The web database example serves a numeric counter as HTML at `/` and JSON at `/counter`. Start with a scripted database to see the request and response bytes, then run the same parsing and route code over HTTPS with PostgreSQL. [Application source](../../programs/web-database/README.md)

## Run the scripted example

From the checkout root on ARM64 macOS, copy the app into a standalone directory. Use the installed toolchain to build it and send three HTTP/1.1 requests on stdin.

```sh
source=programs/web-database
app=$(mktemp -d)
cp "$source/"*.truss "$source/package.lock" "$source/package.tests" "$app/"
mkdir -p "$app/tests/session"
cp "$source/tests/session/"*.truss "$source/tests/session/package.lock" "$app/tests/session/"
truss build --offline --locked "$app"
{
    printf 'GET /counter HTTP/1.1\r\nHost: local\r\n\r\n'
    printf 'POST /counter HTTP/1.1\r\nHost: local\r\nContent-Length: 12\r\n\r\n{"value":17}'
    printf 'GET /counter HTTP/1.1\r\nHost: local\r\n\r\n'
} | "$app/build/aarch64-apple-darwin/web-database"
truss check --replay-only "$app"
truss test "$app"
```

The responses appear in order with JSON bodies `{"value":0}`, `{"value":17}`, and `{"value":17}`. Each request is a separate exchange, and the three exchanges share one in-memory database session. The request code bounds the head and body before parsing an update. The SQL code binds the decoded integer separately from the statement text and returns the session for reuse only after a confirmed commit. The native tests exercise invalid input and retirement after an uncertain commit. [Request parsing](../../programs/web-database/request.truss) · [SQL operations](../../programs/web-database/counter.truss) · [Native tests](../../programs/web-database/package.tests)

## Run the live HTTPS application

The live app serves one request per TLS 1.3 connection. It holds two peer slots so a second client can read the counter while the first stalls. PostgreSQL uses its own trust root and authenticates with SCRAM-SHA-256. The checkout runners create disposable test databases and check the committed value after restarting the app. They also exercise cancellation of a blocked database request and orderly shutdown. [Live app and input format](../../programs/web-database/live/README.md)

All three targets build the same application package. Its manifest selects PostgreSQL and the TCP TLS reactor by their public provider IDs. Both use the approved Rustls engine. Each build resolves the variants for its target and uses the matching package and native bundle locks. [Application manifest](../../programs/web-database/live/package.truss) · [Provider variants](07-packages-and-providers.md#select-a-provider-across-targets)

- **ARM64 macOS.** Set `TRUSS_RUSTLS_NATIVE_DIR` to the approved engine directory. Run `sh programs/web-database/live/check.sh "$openssl_prefix" "$postgres_image_id"` with a TLS 1.3-capable Python and the cached PostgreSQL image. The OpenSSL executable generates test certificates. [macOS prerequisites](../../programs/web-database/live/README.md)
- **ARM64 Linux.** Run `TMPDIR=/tmp sh programs/web-database/live/linux/check.sh truss-bootstrap truss "$approved_tls_bundle"`. The check builds and verifies both images, runs them with the pinned loader, and uses cached Docker images for PostgreSQL and the test client. [ARM64 Linux prerequisites](../../programs/web-database/live/linux/README.md#arm64)
- **Linux amd64.** Pass `--amd64` before the compiler arguments and supply the approved amd64 engine directory. An ARM64 Docker engine uses its cached ARM64 helper images and runs the Truss executables under x86 translation. On an amd64 Docker engine, set `TRUSS_POSTGRES_IMAGE_ID` and `TRUSS_RUNNER_IMAGE_ID` to cached amd64 image IDs in `sha256:<64 hex digits>` form. The helpers need PostgreSQL 18.1 and a runner with OpenSSL, Python, and `readelf`. The runner defaults to the Docker engine's architecture and accepts `TRUSS_DOCKER_PLATFORM` to select the helper platform explicitly. The recorded amd64 runs used translation. [Linux amd64 commands](../../programs/web-database/live/linux/README.md#amd64)

---

← [Concurrent programs](16-concurrency.md) · [Contents](README.md)
