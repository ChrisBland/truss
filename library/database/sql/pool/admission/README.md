# Bounded SQL pool admission

Give concurrent callers a bounded place to wait for a database connection. One coordinator owns the queue, processes one transition at a time, and carries each request’s original monotonic deadline through retries.

## Contract guarantees

At most four requests can wait. Tickets carry the queue ID and a sequence that never wraps. A grant requires a matching head ticket, an available slot, and time remaining before the deadline. Cancellation removes the matched ticket. A rejected operation leaves the caller’s queue intact.

Apply the accepted queue and slot transitions in the same coordinator turn before handing over the connection. The coordinator supplies current monotonic readings, handles cancellation before granting, and owns wakeup and scheduling policy. An arbitrary scheduler’s wakeup and fairness properties remain open. [Contract](admission.truss) · [Slot transitions](../README.md) · [Owned sessions](../owned/README.md)

The concurrent fixtures cover a canceled head waiter, grant of the remaining waiter, and stale lease rejection across a dirty return. The Linux PostgreSQL check requires the prepared ARM64 TLS engine bundle. [Native fixture staging](../../../../network/tls-stream/engine/backend/tests/stage-native-fixture.sh)

```sh
truss test library/database/sql/pool/admission
sh library/database/sql/pool/admission/check-concurrent.sh C0 C2 LOCAL_ARM64_RUNNER_IMAGE_ID
sh library/database/sql/pool/admission/check-sqlite.sh C0 C2 APPROVED_SQLITE_LIBRARIES LOCAL_ARM64_BUILD_IMAGE_ID
sh library/database/sql/pool/admission/check-postgres.sh C0 C2 LINUX_TLS_ENGINE_DIRECTORY
```
