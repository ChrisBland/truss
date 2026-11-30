# Counted JSON streams

Read or write a JSON document a token at a time when transport buffers may split it anywhere. The caller supplies the buffers and a nesting limit. Keep the active parser stack or writer frames with the pending bytes across calls. [JSON grammar and token codec](../json/README.md)

## Contract guarantees

Only a completed token advances the committed parser state. Pending and terminal results preserve the current window and committed stack. Relocation copies pending bytes exactly into a disjoint buffer. A number at an offer boundary needs lookahead or EOF before it can be committed. Continue until the reader accepts the document at EOF.

The writer preserves staged bytes until the sink accepts them. Only a valid positive transfer retires pending output. Interrupted, blocked, and failed transfers leave the pending range available for retry. A staged number preserves its spelling, and output completion requires a closed root and an empty pending window. These guarantees rely on accurate transfer reports and preservation of the committed bytes and frames.

[Contract](json_stream.truss) · [Input vectors](tests/vectors/main.truss) · [Output vectors](tests/vectors/writer_vectors.truss) · [Native pipe fixture](tests/native/main.truss)

```sh
truss test library/encoding/json-stream
sh library/encoding/json-stream/check-linux.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_ARM64_IMAGE_ID
```

The Linux script accepts the two compiler paths for locked cross-builds, strict replay, and rejection. Supply a cached ARM64 image ID to run the binaries offline.
