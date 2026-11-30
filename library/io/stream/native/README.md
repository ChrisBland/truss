# Native stream endpoints

Open a file source, an exclusive file sink, or a nonblocking pipe. A port owns its directions. Close the write direction when input is complete, then drain the read direction to EOF. Check setup status and close the owner even if setup fails.

## Contract guarantees

Every read or write acknowledges at most the offered count and the 4,096-byte per-call limit. A read changes only its acknowledged prefix. EOF, idle, interruption, backpressure, and failure leave the destination intact. An empty offer on a live direction is idle. EOF is observed on a nonempty read.

The native bindings retire a direction even if its close reports a host error. Repeated direction close is harmless, and closing the port consumes it. The checked bindings rely on host descriptor and transfer semantics. Adoption of existing opaque file or pipe handles remains open. [Contract](native_stream.truss) · [File and pipe relay](tests/relay/main.truss) · [Counted network fixture](tests/network-transport/README.md)
