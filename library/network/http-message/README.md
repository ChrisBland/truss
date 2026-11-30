# HTTP message body accounting

Track how much decoded content an HTTP message may deliver. Framing supplies the byte count for each offer and reports the end of the body. This package applies the same accounting across protocol versions and transports.

## Contract guarantees

A successful offer consumes exactly its byte count from the remaining budget. A fixed-length body completes when it reaches the declared length. A body without a declared length completes when the framing layer reports its boundary. An over-budget offer or a premature end of a fixed-length body consumes nothing and leaves the budget intact. [Contract](http_message.truss) · [Package cases](package.tests)
