# Poll registration identities

Keep a delayed readiness event from reaching a replacement connection after a reactor reuses a slot. Each event carries the slot index and the generation of the registration that created it.

## Contract guarantees

A token matches only its active slot and exact generation. Removing a registration cannot affect another slot or a replacement, and registering in a vacant slot advances its generation. A generation at its maximum cannot wrap. Keep each slot’s generation history for as long as events from that source can still arrive. [Public contract](poll_slots.truss) · [TCP reactor](../tcp/reactor/README.md)
