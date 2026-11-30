# Bounded Reader

Transfer a frame whose bytes are already approved. Give the reader the approved view and a logical offset, and advance by the returned count. The same caller proof can be replayed for a memory copy or a checked read from stdin.

## Contract guarantees

On progress, the output prefix equals the corresponding approved bytes, and the suffix stays intact. At zero progress the entire output stays intact. Logical EOF occurs exactly at the approved boundary, even with an empty output offer.

The Darwin provider checks actual stdin bytes against the approved view. The caller must align the descriptor with the logical offset. Physical EOF before the boundary is truncation. A mismatch can consume bytes from the descriptor, so abandon that frame. At logical EOF, subsequent physical bytes are still available. Use Files when the input bytes are not known in advance. [Contract](reader.truss) · [Files](../files/README.md)

## Checked caller and native cases

The checked example parses a length-prefixed frame and publishes it only after consuming the expected bytes. A rejected frame leaves the destination intact. Its completion argument requires the provider calls to return and make progress until the boundary, with interruption and backpressure returned for the caller to handle. [Native cases](package.tests) · [Checkout harness](tests/check.py)

```sh
truss test library/io/reader
python3 library/io/reader/tests/check.py \
    --compiler /path/to/truss --verifier /path/to/truss-bootstrap --replay
```
