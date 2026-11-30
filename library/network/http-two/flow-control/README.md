# HTTP/2 outbound flow control

Track how much DATA a peer has allowed this connection and each stream to send. Charge the full payload, including padding, to both windows. The session commits the two returned windows together when it queues the frame. [HTTP/2 flow control](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.2)

## Contract guarantees

A nonempty DATA reservation needs credit in both windows and debits both by exactly the payload length. An empty END_STREAM frame uses zero credit. WINDOW_UPDATE increments are decoded within the 31-bit range, and an initial-window reduction can leave an active stream with negative credit. The session owns frame limits and must apply a settings change to every active stream without changing the connection window. [Contract](flow_control.truss) · [Peer settings](../settings/README.md)
