# Incremental zlib reader

Decode zlib input in pieces, including streams that require a preset dictionary. Treat produced bytes as provisional until the reader checks the Adler-32 trailer.

## Contract guarantees

Every provisional result gives bounded input and output counts. Verification consumes exactly the four trailer bytes. Retain unconsumed input and keep the history and code tables with the decoder. Publish the staged output after verification, and discard it on stream failure or truncation.

A dictionary request identifies the exact ID from the header. The provider checks the whole dictionary before keeping its trailing bytes within the stream’s history limit. On success the contract proves that the bytes retained match that suffix. A failed installation preserves the history ring so the required dictionary can be supplied on another attempt. [Public contract and workspace requirements](zlib_reader.truss) · [Native and replay cases](package.tests)
