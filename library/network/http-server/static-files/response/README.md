# Static file responses

Choose a conditional or ranged HTTP response for a file that the application has already resolved and opened. Supply the size and strong entity-tag of one stable representation, then send any selected bytes from that same representation.

The provider supports GET and HEAD, entity-tag preconditions, and a single GET byte range. It evaluates preconditions before applying the range. HEAD reports the full representation length and suppresses content. A valid unsatisfiable range produces 416. Unsupported or malformed range forms fall back to a full response.

## Contract guarantees

A selected response stays within the representation. A 200 plan spans the whole file, a 206 plan names a nonempty span, and 304, 412, and 416 plans send no body. A failed head write preserves the output buffer. The source contract establishes these bounds and result shapes. Native cases check conditional decisions and the serialized fields. [Contract](static_response.truss) · [Package cases](package.tests)
