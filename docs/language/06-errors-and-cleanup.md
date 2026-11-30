# 6. Errors and cleanup

Represent an expected failure in the return type. The caller can then handle it, propagate it, or translate it into a different error. A function that owns resources has to account for them on each of those paths.

## Choose an outcome

`Option<Value>` has a `Some(value)` branch and a `None` branch. It is enough when a missing value carries no further information. This helper returns the first byte when it exists.

```truss
function first_present(input: &Slice<UInt8>) -> Option<UInt8>
    effects { read(input) }
{
    if input.len == 0 { None } else { Some(input[0]) }
}
```

`Result<Value, Failure>` has a `Success(value)` branch and an `Error(failure)` branch. The error can name an outcome, carry a diagnostic, or transfer ownership. For example, the caller of a failed send on a bounded channel may need its original buffer back. [Channels](16-concurrency.md)

Use a `match` to make a decision at the current call site. Use `try expression` inside a function returning `Result` to propagate a result with the same error type. It evaluates the expression once. On `Success`, the payload becomes the value of the expression. On `Error`, the error payload moves to the enclosing function's result and that function exits through its registered cleanups. To translate an error type, match and construct the appropriate variant explicitly.

## Register cleanup

`defer close_file(file)` registers a cleanup for a named local owner. The cleanup takes that owner by value and returns `()`. The owner stays available to borrow until the scope exits. Registration reserves its final move, so another close, reassignment, or transfer of the owner fails checking.

A block runs its deferred calls in reverse order of registration. Nested blocks finish their cleanups before outer blocks, and each loop iteration has its own registrations. Returning a value evaluates it first, then runs the cleanups. Normal block completion, explicit `return`, and an error propagated by `try` all follow these rules. A runtime trap stops execution without running the scope cleanups. Use a typed result when failure needs an ordinary recovery path.

Postconditions observe the state after the deferred calls have run.

## Read a byte from a file

This program opens a file, borrows its handle for a read, and closes it on success or a read error. It distinguishes an empty file from one that could not be opened. Put this manifest in a fresh package directory as `package.truss`.

```truss
package "manual-file-byte" {
    requires Files from "truss/io/files" version "1.0.0"
    bind Files to provider "truss/io/files/local" version "1.0.0"
}
```

Save the program as `main.truss`. The Files provider expects path bytes ending in NUL, written here as `\0` inside the literals.

```truss
enum ReadError {
    OpenFailed(UInt32), Empty, Interrupted, ReadFailed(UInt32), InvalidCount,
}

function open_file(path: &Slice<UInt8>) -> Result<F.File, ReadError>
    imports F = Files
    effects { host_io, read(path) }
{
    let file = F.open_read(path)
    let code = F.open_error(&file)
    if code != 0 {
        F.close(file);
        return Error(OpenFailed(code))
    }
    Success(file)
}

function close_file(file: F.File) -> ()
    imports F = Files
    effects { host_io }
{
    F.close(file);
}

function read_first(file: &F.File) -> Result<UInt8, ReadError>
    imports F = Files
    effects { host_io, read(file) }
{
    let mutable buffer: [UInt8; 1] = [0]
    match F.read(file, &mutable buffer) {
        Progress(count) => if count == 1 { Success(buffer[0]) } else { Error(InvalidCount) },
        EndOfInput => Error(Empty),
        Interrupted => Error(Interrupted),
        Failed(code) => Error(ReadFailed(code)),
    }
}

function inspect(path: &Slice<UInt8>) -> Result<UInt8, ReadError>
    imports F = Files
    effects { host_io, read(path) }
{
    let file = try open_file(path)
    defer close_file(file)
    let byte = try read_first(&file)
    Success(byte)
}

function main() -> UInt8 effects { host_io } {
    match inspect(&"sample.bin\0") {
        Success(byte) => if byte != 'A' { return 1 },
        Error(_) => { return 2 },
    };
    match inspect(&"empty.bin\0") {
        Success(_) => 3,
        Error(error) => match error {
            Empty => 0,
            OpenFailed(_) => 4,
            Interrupted => 5,
            ReadFailed(_) => 6,
            InvalidCount => 7,
        },
    }
}
```

From the package directory, create the lockfile and inputs, then run the program.

```sh
truss lock --offline .
printf A > sample.bin
: > empty.bin
truss run .
```

The program exits with status zero when both cases behave as expected. If opening fails, `open_file` consumes the returned handle and passes the error back before `inspect` registers its cleanup. On the empty file, `Files.read` reports `EndOfInput`. `read_first` translates that outcome into `Empty`, and `inspect` runs `close_file` while returning the error. The wrapper deliberately discards the close status. For an operation whose result depends on a successful close, call `Files.close` explicitly and handle its returned status.

Try removing the `defer` line in `inspect` and running `truss check .`. The handle is still borrowed for the read, but the function has lost its cleanup. The checker requires ownership to be accounted for on both the successful return and the error return.

A `try` inside an argument list can also exit after earlier arguments have already moved. For instance, in `commit(owner, try prepare())`, the call cannot receive `owner` if preparation fails. The checker rejects the abandoned owner. Perform fallible preparation before acquiring or moving the resource, or keep it in a named local with an appropriate cleanup while the fallible operation borrows it.

The same ownership rule applies to an explicit `return` and to fields already evaluated in a constructor.

[Files API](../../library/io/files/files.truss)

---

← [Ownership, borrowing, and slices](05-ownership-and-borrowing.md) · [Contents](README.md) · [Packages, imports, and providers](07-packages-and-providers.md) →
