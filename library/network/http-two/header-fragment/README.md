# HTTP/2 header fragments

Find the HPACK bytes inside a complete HEADERS or CONTINUATION frame. The fragment excludes the optional HEADERS padding and priority fields. The session still checks negotiated frame size and CONTINUATION order. [Header blocks](https://www.rfc-editor.org/rfc/rfc9113.html#section-4.3)

## Contract guarantees

A successful result identifies a bounded span with exact endpoints for padding and priority layouts. CONTINUATION uses the whole payload. If a legacy priority field names its own stream, the contract preserves the valid fragment alongside the stream error. This lets a caller update HPACK state before resetting that stream. [Contract](header_fragment.truss) · [Field-block assembly](../server/field-block/README.md)
