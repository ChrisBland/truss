# Files

Read and write host files through owned handles, with either sequential or explicit-offset transfers. The local provider is selected by target. Use an explicit offset when the transfer should leave the file’s current position alone.

## Contract guarantees

A reported transfer fits the offered view. Reads distinguish end of input from interruption and failure. Whole-file reads probe beyond the offered buffer to distinguish exact fit from overflow. Ordinary reads expose count and status guarantees. A byte-level guarantee for the destination suffix and failure frame remains open for those adapters.

When the caller supplies a stable regular file, a successful length query agrees with the image used by positioned reads. Each reported prefix equals the corresponding bytes of that image, and a nonempty offer reaches EOF only at its extent. This requires one live regular descriptor with fixed contents and length for the entire borrow. Opening a file alone establishes only handle and status facts. [Contract](files.truss) · [Native tests](package.tests) · [Host checks](tests/check.py)
