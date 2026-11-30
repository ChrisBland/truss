# Self-hosted amd64 host thunks

The host packer emits all 27 physical thunks in C0's static Linux amd64
linker, in the same order. The inventory comprises four restricted and
descriptor byte I/O adapters, two Memory adapters, four open profiles, eight
descriptor and publication operations, three positioned I/O operations,
one directory batch adapter, three Process adapters, workspace descriptor
paths, and image identity. Each used slot is emitted once. Planned entry offsets are relative
to the appended region. A present entry can start at offset zero. Omitted
entries and invalid plans use `FILE_FAILURE`.

The compiler supplies checked standard-descriptor provenance for the narrower
read/write adapters. C0 uses them for direct literals in 0 through 2. Their
runtime checks admit stdin for reads and stdout or stderr for writes. For the
released Files provider, the compiler chooses the general descriptor route.
`amd64_host_open_plan` distinguishes zero-access and zero-mode literals, the
approved translated literal access flags, literal exclusive directory access,
and a dynamic portable profile checked by its thunk. The exclusive literal is
17825824. The thunk checks zero mode, opens the directory, and acquires a
blocking exclusive flock on the owned descriptor. It retries on EINTR and
closes after another flock error. A dynamic access expression uses the
existing portable-profile validation.

| Operations | Registers or linking requirements |
| --- | --- |
| Byte input/output, directory batches, and descriptor paths | Descriptor in RDI, span base in RSI, extent in RDX. |
| Positioned I/O and stable reads | Descriptor, base, and extent as above, with the offset in R10. |
| Length, close, sync, resize, and mode | Descriptor in RDI, optional second parameter in RSI. |
| Read-only open and unlink | Path base in RDI and extent in RDX. |
| Literal-profile and dynamic-profile open | Path base in RDI, access in RSI, extent in RDX, mode in RCX. The literal path uses translated Linux flags. |
| Exclusive directory open | Path base in RDI, extent in RDX, mode in RCX. The thunk uses its own Linux open flags and preserves the flock error on failure. |
| Create directory | Path base in RDI, mode in RSI, extent in RDX. |
| Rename and child process run | Two counted spans in RDI, RSI, RDX, and RCX. Child process run reads the saved startup stack. |
| Memory map and unmap | Map extent in RDI, result base in RAX and result extent in RDX. Unmap takes base in RDI and extent in RSI. |
| Argument count and copy | Saved initial stack pointer in R12. Copy takes index in RDI, destination in RSI, capacity in RDX. |
| Image identity | Destination in RDI and capacity in RSI. The final thunk addresses a 16-byte trailer immediately after its code. Finalize the SHA-256 trailer after ELF relocation and header writes. |

Run the isolated matrix with a bootstrap supporting the amd64 workspace
descriptor, exclusive directory, and identity bindings, and a Darwin ARM64
self-hosted image. Supply a cached amd64 Linux image ID to add runtime checks.

```sh
sh bootstrap/tests/fixtures/linux-amd64/host-thunks/check.sh \
    "$TRUSS_BOOTSTRAP" "$TRUSS_SELF_HOSTED" "$CACHED_AMD64_LINUX_IMAGE"
```

The four linked Rust references cover all 27 thunks. Each compiler separately
checks, builds and strictly replays the Truss packer. The fixture preserves the
verified reference prefixes and checks byte equality of all eight reconstructed
ELF files. One reference uses the exclusive directory thunk and image identity
together, checking their order and exact trailer. The linked verifier runs on
every copy and rejects separate stdio, directory-lock and digest mutations.
The offline runtime checks stdio, argument truncation, real map/unmap,
bounded image identity, lock contention and release on the same directory inode,
descriptor paths at the exact procfs boundary, the released Files lifecycle,
and child execution with inherited streams and environment.

This fixture qualifies the host bytes, layout and SHA-256 finalization. The
verified Rust prefixes supply their machine code and relocation sites.
Self-hosted host-op argument marshalling and compiler-native bootstrap remain
separate integration work. The inventory describes the static linker profile
and its tested adapters.
