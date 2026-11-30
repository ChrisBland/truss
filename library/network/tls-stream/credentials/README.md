# TLS credential files

Read a nonempty regular file containing a certificate chain, private key, or trust roots into caller-owned storage. The provider accepts files up to 64 KiB. The TLS engine decodes and validates credentials after the read.

## Contract guarantees

Success publishes a bounded, nonempty prefix and preserves the rest of the destination. Every failure leaves the destination unchanged. The provider relies on the selected filesystem for counted reads and file type. The caller controls the lifetime of the loaded bytes. [Contract](credentials.truss) · [Native cases](tests/load/main.truss)
