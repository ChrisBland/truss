# HTTP/2 request headers

Validate a decoded field block as one HTTP/2 request. The provider checks pseudo-header order, lowercase field names, field values, and forbidden connection-specific fields. Ordinary requests use a method, scheme, and path. CONNECT uses an authority with a port. Extended CONNECT is outside this profile.

## Contract guarantees

Each accepted field consumes one field slot and exactly the length of its name and value plus 32 bytes. The state stays within the configured budgets, and rejection provides no replacement state. Completion distinguishes an ordinary request from CONNECT and checks the required pseudo-header slots for each. Pass fields in order and finish at END_HEADERS. The caller retains any bytes it needs before reusing the HPACK output. [Contract](request_headers.truss) · [HPACK block decoder](../hpack/block/README.md)
