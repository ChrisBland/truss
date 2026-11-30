# HTTP/1.x framing

Parse the boundary between the head, body, and next message on an HTTP/1.0 or HTTP/1.1 connection. The package also writes response heads and chunk-size lines into caller-owned buffers.

## Contract guarantees

A head can end in the middle of a receive buffer, and its final empty line can span two reads. The retained-head operation proves that completion occurs at the first `CRLF CRLF`. It copies exactly the bytes through that boundary and preserves the earlier head and the unused destination. An incomplete scan carries the exact partial delimiter into the next offer. The same first-boundary and copy guarantees apply to retained chunk-size and trailer lines under their stated buffer premises.

Request framing, routing, and chunk and trailer metadata expose deterministic projections. Parsing equal byte views with equal offsets gives equal results, and spans for targets and headers stay inside the original input. A fixed payload step consumes exactly the smaller of the available bytes and the declared remainder. A rejected response write leaves the destination untouched.

The HTTP/1 provider accepts origin-form, plain HTTP absolute-form, and the OPTIONS asterisk form. It rejects ambiguous body framing, including duplicate lengths and a length combined with transfer coding. Callers choose head and body limits, apply connection policy, and send any response payload. [Contract](http.truss) · [Provider proof](http-one/package.proof) · [Split-input checks](tests/many/check.py)
