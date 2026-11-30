# SQL owner lifetime across a provider boundary

The fixture binds a small Truss provider to the published scripted `Sql` provider. It opens two sessions from read-only input and closes each successful session exactly once, including cleanup if the second open fails. The selected driver owns each session's typed allocation and proves the private representation. The caller uses the driver's public `idle` and `autocommit` guarantees while the second session stays live across a mutable loan and retirement of the first.

The runner strictly replays the pinned receipt, authors the same receipt from scratch in each compiler, and builds a consumer using replay only. The consumer runs valid opens and an invalid target. Both compilers reject duplicate close, use of facts invalidated by the mutable loan, an unpromised transaction-state fact, a changed dependency receipt, and a contract claiming that every open succeeds. Each rejected update preserves the prior receipt.

The publication rule covers a scalar or unit caller with no modeled storage, a unary constructor taking a read-only byte view, and an exact opaque-owner close. The model check tracks positive unary facts from the checked result branch by nominal owner identity. A move preserves the identity, and a declared write invalidates that owner's facts. The proof depends on the selected provider's published evidence and the typed call, effects, and move rules. Extending this composition to pool-owned parked and borrowed sessions remains open.

```sh
sh bootstrap/tests/fixtures/imported-owner/sql/check.sh /path/to/truss-bootstrap /path/to/truss
```
