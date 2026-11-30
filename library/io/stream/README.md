# Stream transfer accounting

Advance a byte cursor across short transfers. Use the same accounting for file, pipe, network, and memory adapters while keeping each adapter’s own retry and end-of-stream policy.

## Contract guarantees

An accepted progress report advances by exactly its positive count within the offered range. An invalid report, interruption, backpressure, EOF, or failure leaves the cursor unchanged. Idle is valid only for an empty offer. These guarantees describe the report and its effect on the cursor. Physical transfer guarantees come from the endpoint.

The memory adapter copies the largest fitting prefix and preserves bytes outside it. Use the pump to retain pending bytes between endpoints, and a wait policy to keep retries within one deadline. [Contract](stream.truss) · [Memory adapter](memory/memory_contract.truss) · [Pump](pump/README.md) · [Wait policy](wait/README.md) · [Native endpoints](native/README.md)
