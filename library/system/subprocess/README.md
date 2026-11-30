# Subprocess environments and owned standard streams

Launch an explicit executable on ARM64 macOS or static ARM64 Linux with the inherited environment or a replacement environment. An empty replacement supplies no variables. An entry such as `NAME=\0` supplies an empty value. Pass a nonempty NUL-terminated path and pack arguments and environment entries as consecutive NUL-terminated strings.

## Contract guarantees

The result distinguishes invalid launch inputs, host launch or wait failures, and a child’s observed exit status, including a normal exit of 127. A signaled child reports 128 plus the signal number. Source checks cover bounds and terminators. The host supplies the child and environment semantics. [Contract](subprocess.truss) · [Environment fixture](tests/replace/main.truss)

## Owned child stdin and stdout

Start with explicit environment bytes and separate pipe directions. Check setup and close the owner even on failed launch. Parent transfers are nonblocking and report progress within the offer and the 4,096-byte per-call limit. Close stdin after sending the input, then drain stdout to EOF even if the child has exited. Stderr is inherited.

Closing the child owner retires its remaining descriptors and waits for that child, forcing termination if necessary. The caller must be the sole reaper. On Darwin, serialize launches against operations that could inherit descriptors during pipe setup. [Child I/O fixture](tests/stdio/main.truss)

### Wait for owned child I/O

After backpressure, wait only for directions whose transfers are still pending. A supplied cancellation takes precedence over all other outcomes, and readiness flags apply only to requested directions. Keep the original monotonic deadline and resample cancellation after each wait. The provider requests a pause of at most 20 milliseconds, with actual wake time determined by the host. A stdout terminal flag can arrive with readable bytes, so use counted reads to establish EOF. [Wait policy](../../io/stream/wait/README.md)

```sh
sh library/system/subprocess/check-stdio.sh darwin C0 C2
sh library/system/subprocess/check-stdio.sh linux C0 C2
TRUSS_SUBPROCESS_PARENT_ONLY=parent TRUSS_SUBPROCESS_OVERRIDE=parent \
    truss test library/system/subprocess
```
