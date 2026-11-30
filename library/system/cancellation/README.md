# Local cancellation

Give sequential work a shared cancellation decision. The owner requests cancellation, and callers can borrow the source to check the current flag. A copied source is an independent snapshot.

## Contract guarantees

A source starts clear. The first request changes it to requested and returns true. Later requests return false. Each poll reports the flag as it is at the time of the call. Wakeup and coordination across concurrent tasks require separate synchronization. [Contract](cancellation.truss) · [Tests](package.tests)
