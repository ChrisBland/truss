# Run the service daemon on ARM64 Linux

The daemon's shared manifest resolves its ARM64 Linux provider variants using the output target. The target lock pins the native providers, including the stderr log sink, and the shared structured formatter.

Run the checkout check with stock bootstrap and self-hosted compiler paths and a locally cached Debian ARM64 image. The check stages each compiler's copy of the application offline from the target lock, builds and strictly replays both, and verifies the bootstrap image's host thunks. It runs both with networking disabled. Set `TRUSS_DOCKER_CONTEXT` to select a local context. The default is `desktop-linux`.

```sh
sh programs/service-daemon/linux/check.sh /path/to/truss-bootstrap /path/to/truss \
    sha256:88200866dfff7ea7f5cbcb6ec7c8a701889efe6fe859fe64d6990e4b07ea4171
```

Both runs check binary output past pipe capacity, retention of the previous file after a child fails, and separate SIGINT and SIGTERM deliveries while a child waits for input. The signal cases check status 4, the reaped child, unchanged output, and absence of leftover staging files. The harness also compares the JSON records on stderr, checks that stdout is empty, and checks publication with a read-only stderr descriptor.

The Truss proof checks the application bounds and ownership obligations. The linked verification assumes the ARM64 Linux syscall ABI and returning kernel operations and checks the signal mask and zero-time selection thunks. The publication result also depends on caller-controlled staging entries and the filesystem's synchronization semantics. General correspondence for the self-hosted linked image and recovery from interruption during publication remain open. [Application behavior](../README.md) · [ARM64 Linux check](check.sh)

The exec relay uses the same Linux package and adds a direct executable after the destination arguments. Run `sh programs/service-daemon/check-exec.sh linux "$bootstrap" "$self_hosted" "$local_arm64_image_id"` for its two-stage locked replay, linked ABI audit, and native cancellation checks. [Exec relay scope and usage](../README.md#relay-through-an-executable)
