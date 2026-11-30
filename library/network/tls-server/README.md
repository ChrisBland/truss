# Darwin TLS server

Serve TLS 1.2 over an IPv4 listener using an identity from an explicit Darwin keychain. Select the identity with its public certificate. The Security framework retains custody of the private key and controls its use.

## Contract guarantees

Each accept attempt consumes the prepared context and returns an owned stream, including on failure or timeout. Transfers report a byte count bounded by the caller's buffer. Closing the stream releases its context and transport. The provider distinguishes a TLS close notification from an unannounced TCP disconnect.

Use an absolute monotonic deadline for socket waits. A separate handshake budget can start when a peer connects. Those deadlines rely on prompt Security framework calls, Darwin scheduling, and keychain authorization that needs no user interaction. [Contract](tls_server.truss) · [Native cases](package.tests)

```sh
truss test library/network/tls-server
```
