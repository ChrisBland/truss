# Streaming chunked request bodies

Decode an admitted chunked HTTP/1.1 request over successive input windows. Offer the bytes after the head, carry the cursor and line buffer between calls, and keep the unread suffix for the next step. Completion marks the empty line after the trailers, so a pipelined request stays unread. [HTTP chunked coding](https://www.rfc-editor.org/rfc/rfc9112.html#section-7.1)

## Contract guarantees

Each step reports a bounded consumed span whose leading bytes are the payload. The body budget is charged for exactly that payload, and the framing budget for the other consumed bytes. The retained line stays within its buffer and contains no completed line delimiter. The provider distinguishes malformed syntax, premature EOF, and exceeded limits. An application can stream data to a sink and defer its commit until the decoder reports completion. [Contract](http_chunked_body.truss) · [Reactor example](../tests/reactor/README.md)
