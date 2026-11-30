# Working on Truss

- For contract, provider, or application package work, read the [Truss package-authoring skill](skills/truss-package-author/SKILL.md). It covers public provider bindings, private target variants, and proof publication.
- Prove library and application behavior in Truss. Keep proofs checkable and replayable offline on both compiler stages. Record unfinished proof obligations beside the relevant source or fixture.
- Reserve independent Lean and Rust audits for compiler correctness and lowering, the proof language and trusted checker, and operations the toolchain relies on. State the scope and premises of proofs, linked checks, and reference tests.
- Write package tests in Truss and keep them and their fixtures with the package or program that owns them. Run them offline with pinned inputs through the installed toolchain. Keep Python helpers confined to checkout maintenance and independent references.
- Follow the [contributor guide](CONTRIBUTING.md) for compiler development and validation. Batch focused checks, verify shared compiler rule changes on both stages, and report what ran. Reuse passing results while the relevant inputs still match.
- Reserve the full release gate for release candidates or explicit requests. Preserve its fresh proof search and rejection cases.
