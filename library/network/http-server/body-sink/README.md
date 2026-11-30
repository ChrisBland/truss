# HTTP request body sink windows

Hand decoded request content to a sink that can accept fewer bytes than offered. Keep the input window and decoder state stable while the sink is blocked or still owes an acknowledgement.

## Contract guarantees

A valid positive acknowledgement advances by exactly that count. Short progress preserves the rest of the payload for the next offer. The underlying wire span can be released only when the entire staged payload has been acknowledged. Out-of-range counts and stale extents leave the window unchanged and release no input.

The caller supplies the framing span and the sink's counted result. Publication and terminal sink handling belong to the application. [Contract](body_sink.truss) · [Reactor example](../tests/reactor/README.md)
