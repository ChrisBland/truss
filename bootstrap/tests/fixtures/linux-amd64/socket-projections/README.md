# Linux amd64 socket projections

Run `sh check.sh BOOTSTRAP SELF_HOSTED` to build the five existing TCP,
TCP reactor, UDP, Unix pathname socket, and Unix reactor Truss fixtures.
The script stages the exact amd64 package locks and dependencies, then
rebuilds byte-identically through strict replay for both compilers.

C0 independently checks its complete linked images. The checkout comparison
requires C2 to emit the same selected socket syscall thunks, in the same
physical order, and to preserve the exact typed extent guards. The separately
generated application machine instructions are outside the byte comparison.

Supply a cached amd64 image ID as a third argument to exercise both stages
on local loopback, with the Docker network disabled. This also runs the C2
wrong-extent rejection fixture and requires the expected instruction trap.
The tests assume Linux x86-64 socket and syscall semantics and a working
local loopback device.
