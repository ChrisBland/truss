# Nonblocking pipes

Move bytes between two owned pipe directions without blocking on a full or empty pipe. Close unused inherited endpoints after a fork. Once every writer is closed, the reader can drain the remaining bytes and reach EOF. Check setup status and close the owner even if setup failed. [Linux provider](system/linux/README.md)

## Contract guarantees

A positive count fits the offered view. An empty offer reports idle on a live endpoint. A nonempty read can report EOF, and interruption and backpressure are distinct outcomes. The caller chooses whether and when to retry. Closing the owner consumes both remaining directions.

The native bindings rely on host descriptor and transfer semantics. On Darwin, keep concurrent exec out of the interval during which the provider sets close-on-exec. [Contract](pipe.truss) · [Native cases](package.tests)

```sh
suite=library/system/pipe
truss test "$suite"
truss-bootstrap test "$suite"

fixture="$suite/tests/lifecycle"
truss build "$fixture" -o /tmp/darwin-pipe-lifecycle
truss-bootstrap verify "$fixture" --host \
    --image /tmp/darwin-pipe-lifecycle
```
