# HTTP client framing

Write an HTTP/1.1 request and read an HTTP/1.x response from whatever byte stream your application already owns. The client distinguishes informational heads, fixed and chunked bodies, responses with no body, and bodies that end at clean EOF. The caller supplies storage and chooses separate limits for the head, payload, and chunk metadata.

## Contract guarantees

The retained-head parser finds the first complete header delimiter across offers. It copies exactly the consumed prefix and preserves the bytes already buffered and the unused destination. Each of the GET and HEAD classifiers gives the same status and framing result on equal head bytes.

Each body step reports how many input bytes it took and how many of those bytes are payload. The contract charges the two budgets exactly, so the caller can deliver the payload and keep the suffix for the next step or response. The checked chunk step carries split size and trailer lines, identifies the first completed line, and leaves a bad or over-budget payload separator unread. Request-writing calls preserve the destination when they reject input or run out of room.

A premature EOF is truncation for a fixed or chunked body. For a close-delimited body, a clean EOF is the only boundary available. The provider rejects ambiguous length and transfer coding and leaves upgrades, tunnels, I/O deadlines, and content decoding to the surrounding application.

Proof fixtures establish equal payload and unread bytes across independent schedules for selected response profiles. Agreement for all live receive histories, including refills, limits, and malformed metadata, remains open. [Contract](http_client.truss) · [Provider proof](http-one-client/package.proof) · [Partition checks](tests/metadata-line/check.py) · [Client program](../../../programs/http-client/README.md)

```sh
truss test library/network/http-client --case storage-frames --case response-protocol --case request-writer
```
