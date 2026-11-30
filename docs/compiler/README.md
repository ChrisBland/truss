# Compiler Design

Truss has two compiler implementations. C0 is the [Rust bootstrap](../../bootstrap/src/main.rs). The [self-hosted compiler](../../compiler/main.truss) is written in Truss. Both check packages and emit native executables. The Rust toolchain also provides independent checks of selected linked code.

## Compilation pipeline

1. Resolve the target, package bindings, and exact inputs. A workspace can select local sources. A locked build checks the selected source and evidence pins.
2. Parse the source, resolve names and layouts, and specialize generic declarations. Validate the typed core, including ownership, effects, and control flow.
3. Reconstruct the source proof obligations. Replay approved evidence. When the command permits authoring, search for missing proofs of the editable source and check the resulting witnesses.
4. Erase proof-only terms and lower the checked program to a native executable for the selected target. Native verification can independently check selected linked code against the approved inputs and report the host premises it uses.

## Chapters

- [Front end](front-end.md) covers parsing, workspace allocation, typed core, and specialization.
- [Proof checker](proof-checker.md) covers obligation generation, search, and replay.
- [Packages and evidence](packages-and-evidence.md) covers resolution, identities, and evidence admission.
- [Native code](native-code.md) covers layout, calling conventions, lowering, and executable emission.
- [Native verification](native-verification.md) covers independent checks of linked code and host adapters.

## Self-hosting and trust

The offline installer builds C0 with Cargo, then uses the selected compiler sources, target bindings, and pinned dependencies for three successive builds. C0 emits C1. C1 emits C2. The installer checks that C2 reports the same version as C0, strictly replays the compiler package with C2, and uses C2 to emit C3. It compares C2 and C3 byte for byte, then installs C0 as `truss-bootstrap` and exposes C2 through `truss`. [Installer](../../tools/install-truss.sh#L99)

Matching C2 and C3 establishes a fixed point for those inputs. Compiler correctness also requires relating the typed program to the source and the emitted instructions to the typed program. Source proof replay checks the reconstructed claim and its premises. Independent Rust checks inspect selected linked operations, and Lean audits cover named compiler and checker rules. Trust in the host and uncovered lowering remains a premise of running the image. [Lean toolchain checks](../../verification/README.md)

See the [Language Guide](../language/README.md) for writing Truss and the [contributor guide](../../CONTRIBUTING.md) for building and testing the toolchain.
