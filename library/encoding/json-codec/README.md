# Typed JSON fields

Decode complete JSON tokens into integers, Booleans, and UTF-8 strings, or use a field schema to read an object. Supply unique schema names and one presence byte per field. Key matching uses the decoded name, so `"id"` and `"i\u0064"` name the same field. [JSON token stream](../json-stream/README.md)

## Contract guarantees

A successful signed integer decode establishes its exact value. A complete string can decode to at most 256 bytes. A short or rejected string write leaves the destination intact, and success preserves its unused suffix.

A successful field claim changes only the chosen presence byte. Duplicate, unknown, or invalid keys leave the presence table intact. The final check identifies the first missing required field or proves all required fields present. Call it after accepting the complete object and checking each member's value.

[Contract](json_codec.truss) · [Native and replay cases](package.tests)

```sh
truss test library/encoding/json-codec
sh library/encoding/json-codec/check-linux.sh TRUSS_BOOTSTRAP TRUSS_SELF_HOSTED LOCAL_ARM64_IMAGE_ID
```

The Linux script accepts the two compiler paths for locked builds, replay, and rejection. Supply a cached ARM64 image ID to run the binaries offline.
