# HTTP/2 frame turns

Choose the next bounded socket read for a partial HTTP/2 frame or the next write from a queued frame. The caller owns the buffers, retains partial input, and decides when to retry.

## Contract guarantees

The read decision bounds the next extent to the available capacity. A write offer stays within both the queued region and the caller's quantum. An accepted count advances the cursor by exactly that count. Zero or a count outside the offer leaves the cursor unchanged. Keep the pending bytes and the offer inputs stable to retry the same prefix. [Contract](frame_turn.truss) · [Linux check](check-linux.sh) · [Reactor example](../tests/reactor/README.md)
