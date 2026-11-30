# ARM64 Linux Pipe provider

Use the Pipe contract with static ARM64 Linux. Pipe creation makes both ends nonblocking and close-on-exec in one operation. A failed open still returns a closable inert owner. Closing one direction leaves the other available. [Pipe contract](../../pipe.truss)

A write after the last reader closes returns `WriteFailed(32)`. The linked binding protects the caller from the write’s `SIGPIPE` and restores the original thread mask. It depends on the kernel permitting the signal operations and on the thread receiving no unrelated concurrent `SIGPIPE` during the call. [Provider](linux_pipe.truss)
