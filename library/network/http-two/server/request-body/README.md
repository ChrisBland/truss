# HTTP/2 server request bodies

Enforce a request's Content-Length or the server's quota for an undeclared body. Feed application content counts, excluding HTTP/2 padding. HEADERS or trailers bearing END_STREAM count as a zero-byte final offer.

## Contract guarantees

A valid decimal Content-Length has its exact numeric value, and a representable value above quota is reported separately. An accepted offer subtracts exactly its content length. A declared body ends only at its stated length, while an undeclared body can end with quota remaining. Invalid endings, excess content, and offers after completion produce no replacement state. Field uniqueness and flow credit belong to the caller. [Contract](server_request_body.truss) · [Package cases](package.tests)
