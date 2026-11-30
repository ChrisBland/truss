# Counted CSV streams

Read or write CSV one field at a time over short transfers. The adapter uses caller-owned buffers, and your application supplies the source and sink. Keep the pending window until the next transfer commits. [CSV field codec](../README.md)

## Contract guarantees

A complete input field identifies a bounded span in the current buffer. If a field spans offers, retain its pending bytes. Relocation copies them exactly into a disjoint buffer and preserves the destination suffix. A buffer too small for the pending field and its delimiter or lookahead can be replaced before retrying.

The writer keeps a pending chunk intact until the sink accepts it. Only a valid positive progress report retires bytes. Interruption, backpressure, and reported failures preserve the pending range. A field completes when its closing marker has been accepted. The guarantees assume that the source writes the reported prefix and that the caller reports the actual accepted count and preserves pending bytes.

[Contract](csv_stream.truss) · [Native reader](tests/native/main.truss) · [Native writer](tests/native/writer.truss)

```sh
truss test library/encoding/csv/stream
sh library/encoding/csv/stream/check-linux.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_ARM64_IMAGE_ID
```

The Linux script accepts the two compiler paths for locked builds, replay, and rejection. Supply a cached ARM64 image ID to run the binaries offline.
