# Buffered I/O

Keep bytes pending between short reads and writes without growing the buffer. An input step appends to the pending window. An output step advances by the count the destination acknowledges, so the unsent suffix stays available for retry.

## Contract guarantees

Window operations keep the pending range inside the storage. A memory transfer advances the source by exactly the copied count and appends those same bytes without disturbing pending destination bytes. If it makes no progress, both cursors and the destination remain intact.

File and TCP adapters bound the count by the offered range. Cancellation before a read preserves the offered tail. End of input, backpressure, and interruption give the caller different ways to handle a stopped transfer. [Contract](buffered_bytes.truss) · [Host and native cases](tests/check.py)

```sh
truss test library/io/buffered-bytes
python3 library/io/buffered-bytes/tests/check.py --compiler /path/to/truss --replay
```
