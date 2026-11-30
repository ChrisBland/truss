# HTTP routing

Select an application handler by matching the encoded path of a request against a caller-owned route table. The router considers entries in order, excludes the query, and compares the original path bytes, including percent escapes.

## Contract guarantees

A returned match identifies an in-range table entry and a catalog span whose bytes exactly equal the request path. The selected method agrees with the request. HEAD selects the GET handler and marks the response body for suppression. The provider distinguishes a known path with the wrong method from a missing path. [Contract](http_router.truss)
