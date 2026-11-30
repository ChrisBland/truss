# HTTP/2 stream lifecycle and header order

Track which sides of a stream can still send, and ensure a split header block stays contiguous on the connection. The session supplies stream IDs, validates frame payloads, and applies transitions in frame order.

## Contract guarantees

END_STREAM closes the sending side, and reset closes both sides. The lifecycle distinguishes peer misuse, a closed sending side, and disallowed local actions. The connection-wide header guard accepts only CONTINUATION on the pending stream until END_HEADERS, including after a HEADERS frame that also ends its sending side.

When the connection continues after discarding a frame, the session still processes HPACK in order and accounts for discarded DATA. [Contract](stream_state.truss) · [Receive flow](../receive-flow/README.md)
