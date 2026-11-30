# Raw DEFLATE

Decode a DEFLATE stream on its own or inside a container such as gzip. The decoder handles stored, fixed-Huffman, and dynamic-Huffman blocks. Use the one-shot decoder when the input and destination fit in memory, or the incremental decoder when either arrives in pieces. [DEFLATE format](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2)

## Contract guarantees

The decoder reports bounded input and output counts. The output capacity limits expansion. One-shot success identifies the end of the raw stream so the caller can read any following trailer. Failure can leave a partially decoded prefix.

Each incremental step preserves everything beyond its reported output prefix. In the stored payload phase that prefix is proved equal to the input bytes consumed. A step that waits, finishes, or rejects leaves the output unchanged. Retain the unconsumed input and keep the decoder’s history and tables with the cursor.

The stored encoder gives an exact output length and leaves a short destination untouched. The general proof relating compressed blocks to every decoded byte, and the full one-shot output frame, remain open. [Public contract](deflate.truss) · [Incremental proof case](tests/incremental/main.truss) · [Linux check](check-incremental-linux.sh)
