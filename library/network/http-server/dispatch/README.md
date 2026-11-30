# HTTP/1.x request dispatch

Prepare a buffered HTTP/1.x request for application dispatch and serialize the reply. This profile admits complete Content-Length bodies and body-free requests. Chunked bodies and requests that require an interim 100 Continue response need a different dispatch path.

## Contract guarantees

A ready result provides bounded offsets for the parsed head and complete body. Consume through the returned body end to retain any pipelined request. A waiting-body result reports a positive missing byte count within the configured body limit. An unsuccessful response write leaves the entire destination unchanged.

The provider distinguishes over-limit heads and bodies. For HEAD, supply the representation the corresponding GET would send, so the writer can report its length while suppressing the body. The caller owns request routing, the transport, and response policy. [Contract](http_dispatch.truss) · [Reactor example](../tests/reactor/README.md)
