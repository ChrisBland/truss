# Linux random provider

Bind the system random provider to get cryptographic random bytes from Linux. A nonempty request can wait for the kernel’s generator to initialize. Success requires a complete draw. A short draw or syscall error leaves the caller’s buffer untouched and reports unavailable entropy.

The linked audit checks the Linux syscall and its exact-count check. The kernel supplies the generator and its entropy. [Public contract](../../random.truss) · [Kernel implementation](https://codebrowser.dev/linux/linux/drivers/char/random.c.html#1394)
