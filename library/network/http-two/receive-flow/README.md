# HTTP/2 receive flow control

Track how much DATA a peer can still send and how much of that credit can be returned. Maintain one connection window and one window per stream. Charge the full DATA payload, including padding, while delivering only the content span to the application. [HTTP/2 flow control](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.2)

## Contract guarantees

The ledger debits the exact wire charge and returns credit only for bytes already released. Padding may become eligible immediately. An exceeded connection window takes precedence over an exceeded stream window. If only the stream exceeded credit, the discarded bytes are still charged to the connection.

The caller must supply the latest ledgers, with each stream's buffered bytes covered by the connection's buffered count. Install advertised credit when the WINDOW_UPDATE is committed to the outgoing sequence. [Contract](receive_flow.truss) · [Server receive policy](../server/receive/README.md)
