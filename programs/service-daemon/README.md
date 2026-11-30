# Service daemon

`service-daemon DIRECTORY LEAF` starts a worker that forwards stdin to its supervisor through a nonblocking pipe. Supply `DIRECTORY` as an absolute host path and `LEAF` as a single name of at most 255 bytes. The supervisor drains at most 1 MiB and waits for a successful worker exit. It checks for SIGINT, SIGTERM, or expiration of a shared 30-second monotonic deadline while draining and waiting. On cancellation it closes its pipe endpoint and reaps any outstanding worker. [ARM64 Linux build and check](linux/README.md)

```sh
truss build --offline programs/service-daemon
daemon=programs/service-daemon/build/aarch64-apple-darwin/service-daemon
directory=$(mktemp -d)
printf 'completed input\n' | "$daemon" "$directory" latest
cat "$directory/latest"
```

Exit status 0 reports publication and synchronization. Status 1 reports a worker, pipe, filesystem, or signal operation failure. Status 2 reports invalid arguments, 3 an input above the limit, and 4 a stopped supervisor or unavailable clock. Status 5 means the rename succeeded and synchronization is uncertain. Status 6 means the replacement failed and staging cleanup is uncertain.

For an accepted invocation, the supervisor attempts one untimed JSON completion record on stderr after any worker and file cleanup. The message is `service-daemon finished` and the numeric `exit_status` field matches the operation's status. The level is `info` for status 0, `warn` for status 4, and `error` for other statuses. An incorrect argument count prints the usage line.

The log write is synchronous and can delay process exit. Formatting failures and returning sink failures preserve the operation's status. The daemon makes one delivery attempt, so a failed write may leave a partial record. With default signal handling, a stderr pipe whose reader has closed can terminate the process with SIGPIPE. [Structured formatter](../../library/log/structured/README.md) · [Standard log streams](../../library/log/sink/README.md)

The supervisor owns the `Signal` subscription on its original thread. It acquires the subscription after the worker starts and closes it after pipe, worker, and publication cleanup. Closing restores the mask in effect when the supervisor subscribed, preserving the SIGINT and SIGTERM blocks installed by `ProcessWorkers` before the fork.

The replacement helper opens the destination directory once. It creates a new `.truss-replace-` entry through that descriptor, writes the complete contents, and syncs and closes the staged file. It checks for cancellation just before renaming the stage over the selected leaf. Cancellation at this check removes the stage and preserves the prior file. A successful rename proceeds to directory synchronization. The prefix is reserved for staging. Staging names use a monotonic timestamp and a collision counter, and exclusive creation protects existing names. The new entry uses owner read/write permissions subject to the host umask.

Run the native cases and replay with the pinned local library.

```sh
truss test programs/service-daemon
```

The Truss checks bound the paths and transfer offsets, enforce handle consumption, and check the completion helper returns the original status and passes a bounded formatted prefix to the sink. The replacement fixture exercises rejected destinations, preservation after failure, expiry before rename, and publication including an empty file. The child fixture compares the exact file produced from 131,075 bytes transferred by a forked worker. The claims assume returning host operations, sole ownership of the signal subscription and child reaping, staging entries controlled by the caller, and a storage device that honors the returning file synchronization calls.

The shared live harness takes absolute paths to the two compiler builds. Run it in an empty directory. It delivers SIGINT and SIGTERM separately while each worker is blocked on input and checks the exit status, worker reap, retained file, and absence of staging files. It compares the complete stderr records for success, worker failure, and cancellation, checks that stdout is empty, and checks successful publication with a read-only stderr descriptor. It uses `pgrep` for process visibility on Darwin.

```sh
sh /path/to/checkout/programs/service-daemon/linux/native-cases.sh /path/to/c0/daemon /path/to/c2/daemon
```

## Relay through an executable

Pass an absolute `EXECUTABLE` path followed by up to 120 arguments to run a direct child with its own stdin and stdout pipes. The argument strings occupy at most 65,536 bytes including their NUL terminators. The child receives an empty environment and inherits stderr.

```sh
printf 'completed input\n' | "$daemon" "$directory" latest /bin/cat
```

The forked feeder owns the potentially blocking read from daemon stdin. The supervisor owns the separate `Subprocess.Child` and interleaves nonblocking writes to its stdin with drains of its stdout. Transfer buffers are 4096 bytes. The supervisor closes child stdin after feeder EOF, collects at most 1 MiB of stdout, and publishes only after stdout EOF and successful exit from both children. The same rooted replacement stages, syncs, renames, and syncs the destination directory.

When child I/O stops making progress, the supervisor waits up to five milliseconds for the requested live child directions under the same deadline. Pending bytes enable stdin interest. After feeder EOF, the supervisor can wait on remaining stdout. While the feeder can supply another chunk, the supervisor retains its short signal wait. It checks signals and deadline again after child readiness and drains stdout until the counted transfer returns EOF.

The supervisor uses the existing SIGINT, SIGTERM, and 30-second deadline checks while either child is active. Cancellation closes both directions and reaps the exact two direct children before reporting status 4. Launch failure and a nonzero child exit report status 1. A relative executable path or out-of-range arguments report status 2. Output above 1 MiB reports status 3. An arbitrary command's descendants and inherited stderr remain governed by that command and the host.

The Truss proofs check argument packing, transfer counters, and the copied output extent. The linked checks verify the selected child stdin/stdout routes on ARM64 Darwin and static ARM64 Linux. The returning host transfers, sole child reaping, and rooted-directory synchronization premises also apply to exec mode.

```sh
sh programs/service-daemon/check-exec.sh darwin "$bootstrap" "$self_hosted"
sh programs/service-daemon/check-exec.sh linux "$bootstrap" "$self_hosted" "$local_arm64_image_id"
```

The runner checks both compiler stages offline. It relays a binary payload, checks literal arguments and the empty environment, exercises the exact output limit, and retains the previously published file after launch failure, child exit 127, over-limit output, SIGINT, and SIGTERM. It tracks both direct PIDs during cancellation and checks for staging residue.
