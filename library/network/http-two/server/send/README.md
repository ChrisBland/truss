# HTTP/2 server send state

Track a response's acknowledged body offset and stream credit as HEADERS and DATA are queued and written. Keep each frame's stream identity and exact serialized bytes until the transport accepts them.

## Contract guarantees

A commit requires the complete nine-byte frame header and the offered payload. DATA advances the body offset by exactly its payload length and debits both flow windows by that count. HEADERS leaves both windows intact. For an unknown-length response at EOF, an empty terminal DATA advances the stream to completion without using credit or changing the body offset, even when stream credit is zero or negative.

Install the new stream state and connection credit together after a successful commit. The caller owns routing, HPACK encoding, and transport scheduling. [Contract](server_send.truss) · [Counted response source](../response/source/README.md)

```sh
truss test library/network/http-two/server/send
sh library/network/http-two/server/send/check-linux.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_ARM64_IMAGE_ID
```
