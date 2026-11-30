# Scripted HTTP/1.x exchanges

Exercise an HTTP handler with wire bytes and capture its response in a buffer. Use the same request limits as the socket-facing handler. The helper reads fixed-length bodies and identifies chunked requests for a streaming body handler. [HTTP framing](../../network/http/README.md) · [Request planner](../../network/http-server/README.md)

## Contract guarantees

A ready request gives bounded path and body ranges. The end of the body also identifies where a following request starts. Pending input and truncation are distinguished by EOF.

A successful response writes the exact body after the staged head and preserves the output suffix. HEAD, 204, and 304 responses send the head alone. Rejection leaves the output untouched, even if the scratch buffer already contains a staged head.

[Contract](http_test.truss) · [Handler example](tests/handler/main.truss)

```sh
truss test library/testing/http
```
