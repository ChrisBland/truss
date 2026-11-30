# amd64 exclusive directory profile

A checked `open_checked` call with the literal portable access value 17825824
selects the dedicated directory lock thunk. The thunk accepts a bounded
NUL-terminated path and requires mode zero. It opens the directory using
Linux `openat`, then takes a blocking `LOCK_EX` with `flock`. An interrupted
flock retries on the same descriptor. Any other flock failure closes the
descriptor and returns its original error. On success, the caller owns the
live descriptor. Its close releases the lock.

The independent Rust linked checker verifies the exact 120-byte thunk and
the corresponding call destination. The fixture checks the source and proof
receipt, builds the locked package offline, and rejects images altered at
the retry and failure-close instructions. Runtime cases cover bounded path
and mode rejection, the distinction between the literal and runtime access
profiles, a competing process retaining an existing lock, and live Truss
ownership that blocks another contender until close.

```sh
sh bootstrap/tests/fixtures/linux-amd64/exclusive-directory/check.sh \
    "$TRUSS_BOOTSTRAP" "$CACHED_AMD64_LINUX_IMAGE"
```

Runtime evidence assumes Linux directories on a filesystem supporting advisory
flock and both contenders referring to the same inode. The fixture executes
successful lock/close and open rejection. It inspects the linked retry and
flock-error cleanup bytes without injecting a kernel failure.
