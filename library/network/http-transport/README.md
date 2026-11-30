# HTTP/1.x client exchange

Drive one HTTP/1.x request and response over a byte stream that the caller owns. The package writes a closing request, identifies informational and final response heads, and tracks the body and the bytes left for a later exchange.

## Contract guarantees

A ready head stays within the supplied input and configured size limit. A request write reports a count bounded by its destination. Each body step charges exactly the reported payload to the body budget and the other consumed bytes to the framing budget. Advance by the consumed count and keep the unread suffix.

Reuse requires an eligible response, a fully drained body, a live connection, and zero unread bytes. The provider treats ambiguous connection options conservatively. The caller supplies the connection state and reports EOF only when the underlying transport ends cleanly. [Contract](http_transport.truss) · [Package cases](package.tests)
