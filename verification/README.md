# Toolchain verification

The Lean models audit Truss's proof rules and replay, selected compiler lowering and runtime primitives, and the SHA-256 and byte-order operations used for toolchain identities.

Use the Lean version pinned in [lean-toolchain](lean-toolchain) and run from the repository root.

```sh
sh verification/check.sh
```
