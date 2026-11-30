# HTTP/2 counted response sources

Fill a DATA frame from an application source that can return a shorter prefix than requested, such as a positioned file read. Retain that prefix across transport retries and wait for the queued frame to commit before asking for more.

## Contract guarantees

A read is granted only at the committed cursor with no queued frame outstanding. A positive result yields exactly the reported prefix within the grant. For a declared extent, END_STREAM is selected only when that prefix reaches the end. For an unknown extent, EOF permits an empty terminal DATA frame at the committed offset, including when credit is unavailable.

The caller ties the grant to the live stream, its actual wire queue, and the producer's reported bytes. The contract checks those counts and reports. It assumes the producer supplies the reported bytes. [Contract](response_source.truss) · [Send state](../../send/README.md) · [Live server example](../../../tests/reactor/README.md)
