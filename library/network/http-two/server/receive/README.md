# HTTP/2 server request receive state

Track which incoming streams may open and how their request bodies end. The package combines request body limits with HTTP/2 receive credit. The application owns stream slots and supplies complete frames and validated request fields.

## Contract guarantees

New stream admissions advance the connection's highest accepted stream ID. Initial HEADERS and trailers can end a request only when the body state permits it. DATA returns a bounded content span and credit increments within protocol limits. The lower receive-flow and body contracts define the exact padding and debit rules.

Use the latest ledger for each stream, consume its DATA within the turn, and queue connection credit before stream credit. Use the lower-level receive interface to keep data past that turn. [Contract](server_receive.truss) · [Receive flow](../../receive-flow/README.md) · [Request body](../request-body/README.md) · [Live server example](../../tests/reactor/README.md)

```sh
truss test library/network/http-two/server/receive
sh library/network/http-two/server/receive/check-linux.sh C0 C2 LOCAL_ARM64_BUILD_IMAGE_ID
```
