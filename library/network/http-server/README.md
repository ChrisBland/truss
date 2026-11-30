# HTTP request admission

Turn a complete HTTP/1.x request head into a plan for routing and reading its body. The caller chooses the maximum head and body sizes and keeps control of the connection and application handler.

## Contract guarantees

An admitted request has bounded target and path spans and a body budget within the caller's limit. A chunked request starts with the full configured budget. An oversized head returns 431. A rejected request has zero body budget and disallows reuse.

Pass exactly the bytes through the head's first empty line. Use the framing scanner for split reads, then carry the plan's body budget into the decoder or application sink. [Contract](http_server.truss) · [HTTP framing](../http/README.md) · [Body accounting](../http-message/README.md) · [Reactor example](tests/reactor/README.md)
