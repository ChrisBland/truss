# Stream waits

Decide whether to retry a stream operation, pause for readiness, or stop. Carry one absolute monotonic deadline across attempts and resample cancellation after each wait or interruption.

## Contract guarantees

Cancellation takes precedence over expiry. If a blocked operation can pause, the returned delay is a positive whole number of milliseconds within both the remaining time and the caller’s cap. A zero cap disables pauses. With less than a millisecond remaining, the policy allows an immediate attempt instead of rounding up.

Use readings from the deadline’s clock. The selected host wait and scheduler determine when the caller wakes. [Contract](stream_wait.truss) · [Tests](package.tests)
