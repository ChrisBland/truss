# Manual monotonic clock

Test deadline behavior using a clock you advance yourself. Each clock starts at a chosen nanosecond and is independent of the host clock.

## Contract guarantees

A read returns the current value. A successful advance adds exactly the supplied interval, and overflow leaves the reading intact. Use readings from the same clock to measure intervals or construct deadlines. [Contract](manual_clock.truss) · [Deadline arithmetic](../../time/README.md) · [Tests](package.tests)
