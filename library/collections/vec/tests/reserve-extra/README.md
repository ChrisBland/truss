# Vec 1.2 reservation

Bind `truss/collections/vec` 1.0.0 to `truss/collections/vec/inline` 1.0.0 for `reserve_extra(vector, extra, limit)`. The operation reserves space for the initialized length plus `extra` without changing the initialized elements or their order.

If capacity already suffices and is within `limit`, reservation keeps the allocation. Otherwise the provider chooses the larger of the required capacity and twice the current capacity capped at `limit`. An existing capacity or requested extent above `limit` returns `SizeOverflow` before allocation. Every failure returns the original owner with the same allocation, capacity, length, and elements.

The public contract gives callers the preserved length and elements, capacity bounds on success, and allocation preservation on reuse and failure. The provider checks the exact geometric calculation locally. The original operations are available at 1.0.0, including an exact capacity guarantee when `grow` needs a larger allocation.

```sh
truss test library/collections/vec --case reserve-extra
```

The fixture checks the client proof and native behavior. Its runtime cases exercise zero capacity, reuse, doubling, clipping to the limit, a requirement larger than doubling, size overflow, and preservation of a nested owner and its contents.

The release check requires both compilers to regenerate the pinned lock and replay the retained proof offline after the native test.

```sh
sh library/collections/vec/tests/reserve-extra/check.sh /path/to/truss-bootstrap /path/to/truss
```
