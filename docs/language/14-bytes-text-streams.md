# 14. Bytes, text, and streams

A stream can be larger than the memory you have available. Read into a buffer, process the bytes actually returned, and reuse the buffer for the next read. Use a separate limit when an application needs to cap the size of a file or message.

## Copy a file in chunks

This package copies one file to standard output. Its file and command-line providers select their variants for the build target. [Provider variants](07-packages-and-providers.md#select-a-provider-across-targets)

```sh
work=$(mktemp -d)
copy_file="$work/copy-file"
mkdir "$copy_file"
```

Save this as `$copy_file/package.truss`.

```truss
package "copy-file" {
    requires Files from "truss/io/files" version "1.0.0"
    bind Files to provider "truss/io/files/local" version "1.0.0"
    requires Process from "truss/system/process" version "1.0.0"
    bind Process to provider "truss/system/process/system" version "1.0.0"
}
```

Save this as `$copy_file/main.truss`.

```truss
function copy(file: &F.File) -> Bool
    imports F = Files
    effects { host_io, read(file) }
{
    let mutable buffer: [UInt8; 4096] = [0; 4096]
    while true {
        match F.read(file, &mutable buffer) {
            Progress(count) => {
                if count == 0 or count > buffer.len { return false }
                if F.write_all_output(&buffer[0..count]) == false { return false }
            },
            EndOfInput => { return true },
            Interrupted => {},
            Failed(_) => { return false },
        };
    }
    false
}

function main() -> UInt8 imports F = Files, P = Process effects { host_io } {
    if P.argument_count() != 2 { return 2 }
    let mutable path: [UInt8; 1024] = [0; 1024]
    let size = match P.copy_argument(1, &mutable path) {
        Present(count) => count,
        Missing => { return 2 },
        Truncated => { return 2 },
    }
    if size <= 1 or size > path.len { return 2 }
    let file = F.open_read(&path[0..size])
    let copied = F.open_error(&file) == 0 and copy(&file)
    let closed = F.close(file)
    if copied and closed { 0 } else { 3 }
}
```

Build the program and test with a binary file that takes several reads. `cmp` exits successfully and prints nothing when every byte matches.

```sh
truss lock --offline "$copy_file"
copy_image="$work/copy-file-image"
truss build --offline --locked "$copy_file" -o "$copy_image"

printf 'a\000\377b' > "$work/input.bin"
dd if=/dev/zero bs=4096 count=4 >> "$work/input.bin" 2>/dev/null
printf 'end\n' >> "$work/input.bin"
"$copy_image" "$work/input.bin" > "$work/output.bin"
cmp "$work/input.bin" "$work/output.bin"
```

`Process.argument_count` includes the program name. A successful `copy_argument` counts the terminating zero required by the file provider. The program rejects a missing, empty, or truncated path with status 2. The 1024-byte bound applies only to that path.

`Files.read` borrows the open file and the writable slice. A short read is ordinary progress. The program checks the returned count before borrowing the initialized prefix, then calls `write_all_output` to handle partial writes and interruptions. An interrupted read tries again with the same buffer. A nonempty read that returns `EndOfInput` completes the copy. `main` owns the file, so it can close it on each outcome and return status 3 if copying or closing failed. An I/O failure can leave a prefix in the redirected output. The loop depends on the host completing file and output operations. [Files contract](../../library/io/files/files.truss) · [Process contract](../../library/system/process/process.truss)

## Interpret bytes according to their format

A `Slice<UInt8>` gives you byte offsets and a byte length. The copy loop preserves zero bytes, bytes outside ASCII, and malformed text. When a protocol declares that a field contains UTF-8, call `Utf8.validate` on the complete field. Its result includes the byte length of the valid prefix. An invalid result identifies the start of a malformed or truncated sequence. With `Utf8.next_scalar`, a successful decode gives you a Unicode scalar and the byte offset of the next one. A scalar can use one to four bytes, and several scalars can form one user-perceived character. [UTF-8 contract](../../library/encoding/utf8/utf8.truss)

When decoding UTF-8 across reads, give `next_scalar` at least four available bytes at each offset while more input may be coming. With one to three bytes left, retain that suffix and refill. At EOF, validate the retained bytes and report any malformed or truncated sequence. For a binary format, use its specified byte order when interpreting multi-byte fields. The [binary frame project](02-binary-frame.md) reads a length in big-endian order.

File names are another kind of byte sequence. Use counted bytes for processing and give `Files` operations a zero-terminated path. `Paths.join` combines a zero-terminated directory and a counted suffix, and rejects a join that would exceed its output slice. The directory manifest encodes path bytes as hex to preserve names with tabs, newlines, or arbitrary non-text bytes. [Paths contract](../../library/io/paths/paths.truss)

## Keep unfinished data across transfers

The copy loop can consume each read immediately. A parser may have a partial frame in hand, and a nonblocking writer may have bytes still waiting to be sent. `BufferedBytes` represents pending data as a window with `first <= last <= buffer.len`. The pending bytes occupy `buffer[first..last]`.

1. Ask `input_offset` for the start of the writable tail. It returns zero when the window is exhausted, so you can reuse the entire buffer.
2. Pass the tail to the file or socket adapter. Commit exactly the positive count from a successful read with `commit_input`.
3. Give a writer the pending slice. After a short write, call `discard` with the confirmed count and keep the rest for the next attempt.

An empty offered slice reports idle. An interrupted, timed-out, or cancelled attempt gives the caller a chance to retry or stop while keeping the pending bytes. The file adapter reports would-block separately, and the TCP adapter uses an absolute monotonic deadline and distinguishes socket errors from clean EOF. Choose a retry policy that matches the application. For example, a timeout can end a stalled request, while a fixed buffer can be reused for every request. The memory adapter checks exact cursor movement and byte preservation. The host adapters check returned counts against the submitted views, with actual I/O supplied by their providers. [Buffered I/O](../../library/io/buffered-bytes/README.md) · [TCP library](../../library/network/tcp/README.md)

---

← [Reusing proofs and checking executables](13-reusing-proofs.md) · [Contents](README.md) · [Project — Build a directory manifest](15-directory-manifest.md) →
