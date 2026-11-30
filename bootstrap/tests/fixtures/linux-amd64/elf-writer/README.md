# Self-hosted amd64 static ELF writer

The writer takes encoder-checked x86-64 text and an optional appended region
for audited Linux thunks. The encoder supplies a sorted table of byte offsets
for function and thunk starts. Each call identifies an `E8 00 00 00 00` site
in the text and a declared destination across the two regions. The entry point
must be a declared function in the text. Set `capture_stack` for the established
`mov r12, rsp` entry sequence used by the argv-backed thunks.

`amd64_elf_image_size` gives the required allocation. `amd64_elf_link` returns
the written extent or zero for a rejected object. The validation pass precedes
writes. The writer emits a single 4 KiB-aligned read/execute load segment and
an explicit read/write stack segment. The entry uses the aligned initial Linux
stack to call the selected function and exits with the returned value. Code and
the appended region each have a 128 MiB limit, so every accepted signed
displacement fits in rel32. A caller that uses the image identity thunk can
include a reserved 16-byte trailer in the appended region and finalize it after
the writer returns.

Run the focused fixture with the ARM64 Darwin compiler pair and a local
offline amd64 ELF runner.

```sh
sh bootstrap/tests/fixtures/linux-amd64/elf-writer/check.sh \
    "$TRUSS_BOOTSTRAP" "$TRUSS_SELF_HOSTED" "$OFFLINE_AMD64_RUNNER"
```

Both stages independently compile the Truss writer and replay its source
proofs for the size and signed displacement helpers. The false backward
displacement postcondition exercises proof rejection. The executable checks
object rejection with a sentinel destination and emits two images for exact
comparison to Rust bootstrap builds. The first has forward and backward local
calls, and the second calls the audited argument-count thunk with stack capture
enabled. The same locked Truss packages generate the Rust references
at check time. The Rust linked checker accepts each resulting image before the
runner exercises both local relocation directions and argument counts of one
and two.

These checks cover the writer interface on the two concrete machine objects.
The encoder must supply real instruction starts and audited thunk content.
Target dispatch, compiler lowering, host admission, and cryptographic trailer
finalization are separate integration steps.
