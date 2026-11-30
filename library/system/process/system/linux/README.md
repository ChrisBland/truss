# ARM64 Linux Process provider

Read the running process’s arguments or run one explicit executable and wait for it. Use a nonempty NUL-terminated path and pack each additional argument as a NUL-terminated string. An empty argument is one NUL byte. The path becomes the child’s first argument, and the child inherits the initial environment and standard streams.

The provider reports the selected child’s exit status, or 128 plus its terminating signal. An execution failure has its own outcome, distinct from exit status 127. The linked adapter checks argument bounds, routes launch failures separately, and waits for the exact child. Linux supplies the startup vectors, descriptor inheritance, and execution and wait semantics. [Contract](../../process.truss) · [Provider](linux_process.truss)
