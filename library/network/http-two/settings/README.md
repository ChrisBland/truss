# HTTP/2 peer settings

Apply a peer's SETTINGS frames to the values used by the connection. Entries take effect in wire order, so a later valid value for the same setting replaces the earlier one. Unknown identifiers are ignored. [HTTP/2 SETTINGS](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.5)

## Contract guarantees

An accepted frame is on stream zero and contains an exact count of whole six-byte entries. Acknowledgements have empty payloads and leave the peer state unchanged. A bad frame or entry leaves the entire prior state intact, even if an earlier entry was valid. The per-entry contract specifies which setting changes and bounds the maximum frame and initial window sizes.

The session sends acknowledgements, tracks outstanding local settings, and applies initial-window changes to active streams. [Contract](settings.truss) · [Flow control](../flow-control/README.md)
