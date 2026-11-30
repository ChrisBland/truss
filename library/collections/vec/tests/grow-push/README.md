# Vec 1.4 grow-on-push

Bind `truss/collections/vec` 1.0.0 to `truss/collections/vec/inline` 1.0.0. The public contract checks
the capacity calculation, growth and reuse, preservation of the initialized
prefix, and the exact element inserted at its endpoint. Failure returns the
original vector and the original incoming element, including nested resource
identities, and identifies the precise reserve limit or allocation request.

The native fixture checks scalar and record values, nested owner preservation,
and retrying a failed push. Both compilers check fresh proofs and replay.
Rejection cases cover an unrelated prefix, substituted owners on either result
arm, and a stale inserted-value claim after overwriting the slot.

```sh
sh library/collections/vec/tests/grow-push/check.sh /path/to/truss-bootstrap /path/to/truss
```
