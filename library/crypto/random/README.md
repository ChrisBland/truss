# System randomness

Request bytes from the operating system’s cryptographic random generator. The system binding supports macOS and Linux. The operating system supplies the entropy. [Linux provider](system/linux/README.md) · [Darwin ABI](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/kern/syscalls.master)

## Contract guarantees

Each request is limited to 256 bytes. Use the destination after a successful draw. If the request is too large or the system cannot supply the whole draw, the destination keeps its original contents. The system provider accepts an empty request immediately.

The provider’s argument relies on the host filling the offered span on success, staying within it, and releasing the address when it returns. [Public contract](random.truss) · [Linked Darwin adapter audit](../../../bootstrap/tests/stage_one/entropy_native.rs)
