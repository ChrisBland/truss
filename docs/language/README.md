# The Truss Language Manual

Truss is a systems programming language designed for agent-written software. A function can declare what it returns, what state it can change, and what its callers must establish. Truss checks those promises during the build. A provider implements a public contract, and callers can use its checked guarantees without depending on the provider's private code.

This manual assumes you have written programs in another language. It starts with a program you can run and a small proof you can check. Later projects use the same ideas to manage resources, compare directory contents, and serve HTTP. The examples target arm64 macOS. Run their commands from the repository root unless a chapter gives a different working directory. The first chapter puts the toolchain commands on your path.

## I. Getting started

1. [Install and run Truss](01-getting-started.md)
2. [Project — Check a binary frame](02-binary-frame.md)

## II. The core language

3. [Values, functions, and control flow](03-values-and-control-flow.md)
4. [Records, enums, and matching](04-records-and-enums.md)
5. [Ownership, borrowing, and slices](05-ownership-and-borrowing.md)
6. [Errors and cleanup](06-errors-and-cleanup.md)

## III. Packages and guarantees

7. [Packages, imports, and providers](07-packages-and-providers.md)
8. [Effects and host interfaces](08-effects-and-host-interfaces.md)
9. [Writing contracts](09-writing-contracts.md)
10. [Proving a contract](10-proving-a-contract.md)
11. [Generics, storage, and collections](11-generics-storage-collections.md)
12. [Testing Truss programs](12-testing.md)
13. [Reusing proofs and checking executables](13-reusing-proofs.md)

## IV. Building real programs

14. [Bytes, text, and streams](14-bytes-text-streams.md)
15. [Project — Build a directory manifest](15-directory-manifest.md)
16. [Concurrent programs](16-concurrency.md)
17. [Capstone — Build a web database service](17-http-service.md)

## Reference

- [Language syntax and built-ins](reference-language.md)
- [Toolchain, packages, and evidence](reference-toolchain.md)
- [Compatibility](compatibility.md)
- [Standard library and toolchain limits](reference-library.md)
