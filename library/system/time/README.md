# Monotonic time and deadlines

Compute elapsed time and carry an absolute deadline across operations. Give each operation the same deadline so that retries still use the original time budget. All readings must come from the same monotonic clock.

## Contract guarantees

Deadline construction reports overflow instead of wrapping. An elapsed-time calculation rejects reversed readings. Valid results give the exact sum or difference. Remaining time is zero at and after the deadline, and expiry includes equality. Clock readings and wakeup behavior come from the selected host provider. [Contract](time.truss) · [Tests](package.tests)
