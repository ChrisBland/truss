# Shutdown signals

Handle SIGINT and SIGTERM as events on the thread that owns a subscription. One successful wait consumes one selected event. The host can coalesce repeated pending deliveries of the same standard signal.

## Contract guarantees

The subscription is an owned resource, including after failed setup. A wait accepts at most 1,000 milliseconds and distinguishes a consumed event from idle, interruption, and host failure. Restoring a subscription reverses only the mask bits it added, preserving signals that were blocked before it subscribed. The native bindings leave the subscription active if restoration fails, so the caller can retry.

Keep the subscription on its creating thread and make it the sole consumer of its selected signals. Other threads that could receive them must keep them blocked. The caller owns the policy for pending signals when restoring the original mask, and actual wake time depends on host scheduling. [Contract](signal.truss) · [Signal delivery fixture](tests/child/main.truss)
