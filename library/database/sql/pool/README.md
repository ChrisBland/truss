# SQL pool slot transitions

Track when one SQL pool slot is available, checked out, or retired. Keep a unique ID and one authoritative state for each slot, and serialize transitions against it. The caller holds the actual connection alongside the slot.

## Contract guarantees

Checkout advances the generation exactly once. A return must match the slot ID and current generation, so a stale or cross-slot lease cannot authorize changing the slot. A rejected transition preserves the slot. The last usable generation forces retirement even if the connection would otherwise be reusable. Replace an exhausted slot with a fresh ID.

Give back a connection as reusable only when the driver confirms it is idle in autocommit. Use an owned-session provider to carry the connection and the admission package to coordinate waiting callers. [Contract](pool.truss) · [Owned sessions](owned/README.md) · [Admission](admission/README.md)
