# Incremental gzip and zlib compression

Write a gzip member or zlib stream to a sink that can accept partial writes. Input can arrive in pieces. The writer produces the selected container’s framing and tracks the checksum of its accepted input.

## Contract guarantees

Staging reports how much input it accepted and adds that exact count to the input size modulo 2³². The provider updates the selected checksum over the accepted prefix. Completion means every byte of the final output, including the trailer, has been acknowledged.

A sink acknowledgement advances the pending cursor by exactly the accepted count and leaves the input size, checksum, and unfinished bits intact. A retry consumes nothing. Keep the pending bytes with their cursor between calls and stage more input only after they drain. [Public contract](container_writer.truss) · [Native and rejection cases](package.tests)
