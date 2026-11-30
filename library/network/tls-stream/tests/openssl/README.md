# TLS stream interoperability fixtures

Check the TCP-backed TLS client, listener, and two-peer reactor against independent Python and OpenSSL peers. The cases cover trust and identity, version and protocol negotiation, clean closure and truncation, and independent progress during backpressure. The runners use disposable local certificates and verify the locked engine for each image before execution.

## Run the fixtures

On ARM64 macOS, run from this directory. Pass the OpenSSL installation for the reference peers and both compiler executables. Set `TRUSS_TLS_TEST_PYTHON` to a Python with TLS 1.3 support.

```sh
sh check-server.sh OPENSSL_PEER_PREFIX TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED
```

On Linux, pass a cached build image with Python, a C compiler, and the OpenSSL development files. The runners use Docker with networking disabled.

```sh
sh check-linux.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_BUILD_IMAGE_ID
sh check-linux.sh --amd64 TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_BUILD_IMAGE_ID
```

Set `TRUSS_RUSTLS_NATIVE_DIR` to the prepared native closure for the target on Linux. On macOS the helper can instead build the adapter offline from the pinned Cargo lock. [Adapter build instructions](../../engine/backend/README.md)
