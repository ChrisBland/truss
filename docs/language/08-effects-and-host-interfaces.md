# 8. Effects and host interfaces

A borrowed slice grants access to a particular range of elements. An effect declaration says which access a function may use. `read(input)` permits reading through `input`, and `write(output)` permits writing through `output`. A write effect requires a writable place or mutable borrow. Declare both effects if the function reads and writes through the same borrow.

## Copy a byte

Create a package for this example.

```sh
work=$(mktemp -d)
printf '%s\n' 'package "copy-first" {}' > "$work/package.truss"
```

Save the following as `main.truss` in that directory.

```truss
function copy_first(input: &Slice<UInt8>, output: &mutable Slice<UInt8>) -> Bool
    effects { read(input), write(output) }
{
    if input.len == 0 or output.len == 0 { return false }
    output[0] = input[0]
    true
}

function main() -> UInt8 effects { write_stdout } {
    let input: [UInt8; 1] = ['A']
    let mutable output: [UInt8; 1] = [0]
    if copy_first(&input, &mutable output) == false { return 1 }
    write_byte(output[0])
    write_byte('\n')
    0
}
```

```sh
truss lock "$work"
truss run "$work"
```

The program prints `A` followed by a newline. `copy_first` reads and writes through borrowed parameters, so it declares those effects. The call in `main` borrows its own local arrays, and `main` declares `write_stdout` for its two `write_byte` calls. A function that forwards its own borrowed parameter has to account for the callee's accesses through that parameter.

Remove `write(output)` from `copy_first` and run `truss check "$work"`. The self-hosted compiler reports `undeclared effect or conflicting borrow` at the assignment. Restore the effect, then remove `write_stdout` from `main`. The same diagnostic now points at the first `write_byte` call. The [ownership chapter](05-ownership-and-borrowing.md) covers how overlapping access can also produce this diagnostic.

A write effect grants permission. To promise which byte changes, or what happens when one slice is empty, add a [postcondition](09-writing-contracts.md).

## Call the host through a provider

The byte I/O built-ins declare distinct effects. `read_byte` uses `read_stdin`, `write_byte` uses `write_stdout`, and `write_error_byte` uses `write_stderr`. For files, sockets, and clocks, programs normally import a library contract. These interfaces use `host_io` and any named access effects on caller memory. Their signatures describe such details as partial transfer and error results.

The macOS variant of the `truss/io/files/local` provider implements `Files` using the target's I/O interface. It declares this external function inside its implementation. [Variant source](../../library/io/files/local/macos/darwin_files.truss) · [Provider selection](07-packages-and-providers.md#select-a-provider-across-targets)

```truss
external function host_read(fd: UInt32, output: &mutable Slice<UInt8>) -> UnsignedWord
    effects { host_io, write(output) } = "read";
```

This declaration binds the Truss signature to the supported host operation `read`. The compiler checks external declarations against the target's audited operations, including their signatures and effects. The provider translates the result into a `FileTransfer` so callers can distinguish progress, end of input, interruption, and failure. [Files contract](../../library/io/files/files.truss)

The host verification scope checks resolved adapters and calls under named assumptions, including the host honoring the buffer extent passed to a read.

A function or public operation can declare `preserves_stdout`. The compiler checks every body in its statically reachable source call graph, including cleanup and paths that trap, for preservation of the standard-output write trace. The admitted host calls include audited descriptor reads, private storage mapping and release, and errno reads. The diagnostic byte operation relies on standard error and standard output being separate streams. The check requires concrete source for each provider body in that call graph.

Use the effect to check a preparation function that reads input and prepares data before a separate output function runs. The effect is independent of whether preparation returns, and a function that declares it cannot also declare `write_stdout`.

---

← [Packages, imports, and providers](07-packages-and-providers.md) · [Contents](README.md) · [Writing contracts](09-writing-contracts.md) →
