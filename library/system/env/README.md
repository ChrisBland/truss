# Environment lookup

Read a named entry from the running process into a counted buffer. Values are bytes without their terminating NUL. The system provider supports ARM64 macOS and static ARM64 Linux and assumes the environment table stays live and stable during the call.

## Contract guarantees

A written value fits the destination and the 65,535-byte limit. An existing empty value is distinct from a missing entry. If the destination is too short, the provider reports the required count. Empty, missing, and rejected lookups preserve the destination. Malformed names, oversized values, and an exhausted search budget have distinct results. [Contract](env.truss) · [Lookup fixture](tests/lookup/main.truss)
