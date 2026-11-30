# Counted TCP and TLS transfers

Run the same stream pump over a plain TCP connection and an authenticated TLS connection. The fixture borrows the connection, uses the same offered window for the transfer and its accounting, and carries one deadline across retries. It compares the exact bytes at the destination and checks preservation when there is no progress.

TCP exercises short transfers, half-close, and draining to EOF. TLS uses an independent OpenSSL peer and distinguishes an authenticated close from truncation. A TLS write waiting for readiness retries the same bytes and offset. The borrowed-owner adapters are checked in the application. Resolving a transport-owned type in a standalone adapter contract remains open. [OpenSSL reference peer](../../../../../network/tls-stream/tests/openssl/loopback-peer.c)

Run from this directory with the two installed compilers.

```sh
sh check-tcp.sh TARGET BOOTSTRAP SELF_HOSTED
sh check-tls.sh TARGET BOOTSTRAP SELF_HOSTED TLS_ENGINE_DIRECTORY PEER CERTIFICATES
```

For TCP on ARM64 or amd64 Linux, add the SHA-256 ID of a cached runner for the target to execute the binaries. Without that ID, the runner performs locked builds, replay, and rejection cases. For TLS, build the OpenSSL peer for the selected target and provide its certificate directory containing `server.pem`, `server.key`, `trusted.pem`, and `wrong.pem`. Linux TLS also takes a cached ARM64 runner image ID as the final argument. The staging helper checks the engine and loader against the fixture lock, and the Linux fixtures use loopback in a network-disabled container. [Native staging](../../../../../network/tls-stream/engine/backend/tests/stage-native-fixture.sh) · [Certificate generator](../../../../../network/tls-stream/tests/openssl/fixture-certs.sh)
