# 2. Project — Check a binary frame

This project checks whether a byte buffer holds the payload declared by its header. The first two bytes encode a payload length in big-endian order. The frame `[0, 3, 10, 20, 30]` declares three bytes and supplies all three.

The example splits the work across a contract, a provider, and an application package. The contract promises how to interpret the first two bytes. The provider implements that interpretation. The application decides whether the declared length fits the buffer it has received.

## Run the example

Copy the checked-in package so you can experiment with its input. It comes with a local store containing the required packages. Lock the copy offline for your installation target.

```sh
work=$(mktemp -d)
frame="$work/frame-check"
mkdir "$frame"
cp programs/frame-check/main.truss programs/frame-check/package.truss programs/frame-check/package.lock "$frame/"
cp -R programs/frame-check/packages "$frame/"
truss lock --offline "$frame"
truss check "$frame"
truss run "$frame"
```

The program exits with status zero and produces no output. This is its entry point in [the example source](../../programs/frame-check/main.truss).

```truss
function main() -> UInt8 {
    let frame: [UInt8; 5] = [0, 3, 10, 20, 30]
    if payload_fits(&frame) { 0 } else { 1 }
}
```

The array owns five bytes. The expression `&frame` lends the bytes to `payload_fits` as a read-only slice, a view of the array and its length.

## Read the length

The package manifest selects an implementation of `FrameLength`. The `imports` clause gives the contract a local name, `Frame`, so the caller can use `Frame.read`. The binding tells the build which provider implements that call. [Package manifest](../../programs/frame-check/package.truss)

```truss
function payload_fits(bytes: &Slice<UInt8>) -> Bool
    imports Frame = FrameLength
    effects { read(bytes) }
{
    match Frame.read(bytes) {
        Success(length) => {
            proof { assert bytes.len >= 2 }
            UnsignedWord(length) <= bytes.len - 2
        },
        Error(_) => false,
    }
}
```

The contract promises an error when the slice has fewer than two bytes. Otherwise it promises a successful result equal to 256 times the first byte plus the second. The provider must satisfy both cases. [Public contract](../../programs/frame-check/packages/net/frame-length/1.0.0/frame_length.truss) · [Provider](../../programs/frame-check/packages/net/big-endian-frame-length/1.0.0/big_endian.truss)

The `match` gives the checker the fact that the read succeeded in the first arm. The caller can then prove there are at least two bytes and safely subtract the header size. The `proof` block is checked during the build. The final comparison runs on the actual input. It accepts a buffer with additional bytes after the declared payload.

## Try two failures

In your copy of `main.truss`, change the array to `[0, 4, 10, 20, 30]`. The header still decodes, but the frame supplies only three of the four bytes it declares. Run it again and inspect the status.

```sh
truss run "$frame"
printf 'status %s\n' "$?"
```

The status is `1`. A one-byte array, declared as `[UInt8; 1]` and initialized to `[0]`, also returns `1`. That input takes the reader's error branch because the header itself is incomplete.

Now change the proof to `assert bytes.len >= 3` and try `truss check "$frame"`. The check rejects the assertion. A slice with exactly two bytes can have a valid header, so success only gives you the lower bound of two. Restore the assertion to continue.

The runs exercise particular inputs. The proof has to follow from the contract for every successful read that can reach the assertion. Chapters [Writing contracts](09-writing-contracts.md) and [Reusing proofs and checking executables](13-reusing-proofs.md) return to this distinction and show how to verify a replacement for the reader.

---

← [Install and run Truss](01-getting-started.md) · [Contents](README.md) · [Values, functions, and control flow](03-values-and-control-flow.md) →
