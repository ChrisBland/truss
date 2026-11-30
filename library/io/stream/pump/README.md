# Counted stream pump

Keep a buffer’s pending window between a counted source and sink. Refill once the current bytes have drained. On a short write, retry from the first byte the sink has yet to acknowledge.

## Contract guarantees

An accepted read can fill only an empty pending window, with a count within its offer. An accepted write advances by exactly the acknowledged count and leaves the rest pending. Interruption, backpressure, and rejected reports preserve the window. An end report is invalid for the sink.

Supply the same offered range to both endpoint and pump. The endpoint supplies the actual byte and progress guarantees. [Contract](pump.truss) · [Tests](package.tests)
