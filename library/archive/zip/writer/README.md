# Classic ZIP writer

Build a deterministic single-volume ZIP archive from a list of regular files. File order follows the input, and the filename policy accepts relative UTF-8 paths. The writer supports stored files and fixed-Huffman DEFLATE for files up to 32 KiB. [Archive path policy](../../path/README.md) · [Fixed encoder](../../../compress/deflate/fixed/README.md)

## Contract guarantees

A successful write publishes one complete archive prefix. The reported directory range ends exactly at the footer, and bytes after the reported archive length are preserved. A rejected request leaves the destination untouched. Budget for separate staging and output buffers that can each hold the complete archive.

The provider rejects duplicate names and file-as-parent conflicts such as `a` and `a/b` in either order. It compares names byte for byte at path boundaries. A general proof of archive-wide collision handling remains open, and host-specific name equivalence has its own rules. [Public contract](zip_writer.truss) · [Native and replay cases](package.tests)
