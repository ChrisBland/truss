# HTTP/2 frame headers

Read and write the nine-byte header at the start of every HTTP/2 frame. Use the declared payload length to find the next frame in a receive buffer. Payload decoding and connection state are handled by separate packages. [HTTP/2 framing](https://www.rfc-editor.org/rfc/rfc9113.html#section-4)

## Contract guarantees

The header codec proves the exact payload length, stream ID, type, and flags represented by the wire bytes. Reading ignores the reserved bit. Writing clears it and changes only the first nine bytes. An out-of-range field or short destination leaves the buffer unchanged.

Frame inspection distinguishes a short header, a short payload, and a limit violation. A complete frame names a bounded payload ending at exactly nine bytes plus the declared length. Separate header checks cover the stream and length rules for common control frames. [Contract](http_two.truss) · [Connection startup](preface/README.md) · [Header-block decoding](hpack/block/README.md) · [Live server example](tests/reactor/README.md)
