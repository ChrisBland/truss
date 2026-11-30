# 9. Writing contracts

A contract turns a function's behavior into facts a caller can use. Start with the promise you want to rely on at a call site. For a budget, it might be that spending exactly the requested amount reduces the remaining balance by that amount.

## Specify a state change

Create a package and save the example below as `main.truss` in that directory.

```sh
work=$(mktemp -d)
printf '%s\n' 'package "spend-budget" {}' > "$work/package.truss"
```

```truss
record Budget {
    remaining: UInt32,
}

function spend(budget: &mutable Budget, amount: UInt32) -> UInt32
    effects { read(budget), write(budget) }
    requires amount <= budget.remaining
    ensures result == budget.remaining
        and to_natural(budget.remaining) + to_natural(amount) == to_natural(old(budget.remaining))
    terminates
{
    budget.remaining = budget.remaining - amount
    budget.remaining
}

function main() -> UInt8 {
    let mutable budget = Budget { remaining: 8 }
    let left = spend(&mutable budget, 3)
    proof { assert left == 5 and budget.remaining == 5 }
    0
}
```

```sh
truss lock "$work"
truss check "$work"
truss run "$work"
```

- `requires` gives the caller an obligation and gives `spend` a fact on entry. Here it establishes that subtraction cannot underflow. For an amount read at runtime, branch on whether it fits before calling `spend`.
- `ensures` gives a caller facts on each return from the function. `result` refers to the returned value, `budget.remaining` to the resulting field, and `old(budget.remaining)` to that field on entry. `to_natural` expresses the arithmetic in the proof's unbounded nonnegative domain.
- `terminates` asks the checker to establish that each call meeting the preconditions returns in finitely many steps without a language trap. This requires proving access and arithmetic bounds, using callees with their own termination claims, and supplying a decreasing measure for each reachable loop. [Proving a contract](10-proving-a-contract.md)

The write effect grants mutation, while the postcondition specifies its result. A promise that the balance never increases would allow an implementation to set the balance to zero. The sum in the actual postcondition fixes the amount spent. The assertion in `main` follows from the initial value, the argument, and those declared guarantees.

## Break the caller and the implementation

Change the call to spend `9`. `truss check "$work"` rejects the caller's proof obligation. Both compilers identify the call and the `requires` clause it failed to meet.

Restore the call and change the assignment inside `spend` to `budget.remaining = 0`. The call meets the precondition again, but the implementation can no longer prove the postcondition. Both compilers report `proof.postcondition`. The equality between `result` and the remaining balance still holds. Look at the failed sum in the diagnostic and the function exit where the checker needed it.

The same diagnostic helps distinguish early returns from loop exits. Suppose a scan promises that every earlier reading is at most the threshold and that the returned reading, if present, is strictly above it. Changing the early-return test from `readings[i] > limit` to `readings[i] >= limit` admits equality. The checker points to the guarded promise about `readings[result] > limit` and to the `return i` that now admits an equal reading. [Complete scan](../../bootstrap/tests/fixtures/threshold-scan/main.truss)

## Publish a contract for more than one provider

A function declaration inside a `contract` block publishes the signature, effects, and proof clauses. The frame project's contract also publishes the error enum. [FrameLength source](../../programs/frame-check/packages/net/frame-length/1.0.0/frame_length.truss)

```truss
contract FrameLength {
    enum ParseError { TruncatedHeader }

    function read(bytes: &Slice<UInt8>) -> Result<UInt16, ParseError>
        effects { read(bytes) }
        ensures if bytes.len < 2 {
            result == Error(TruncatedHeader)
        } else {
            match result {
                Success(length) => to_natural(length)
                    == 256 * to_natural(bytes[0]) + to_natural(bytes[1]),
                Error(_) => false,
            }
        }
        terminates
}
```

The provider supplies the body in an `implementation` block. Its `read` inherits the effects and proof clauses from `FrameLength.read`. The checker validates the provider against that declaration, including its early return. The caller can establish its own obligations from the public contract. [BigEndian provider](../../programs/frame-check/packages/net/big-endian-frame-length/1.0.0/big_endian.truss)

Decide which invalid inputs callers can rule out and which they should handle as ordinary results. `spend` requires a sufficient balance. `FrameLength.read` accepts even an empty input and describes the resulting error. That makes it suitable for parsing bytes at an input boundary.

## Bound a product

Widen the operands before multiplying when their product needs a larger result type.

```truss
function area(width: UInt8, height: UInt8) -> UInt16
    ensures result <= 65025
    terminates
{
    UInt16(width) * UInt16(height)
}
```

The inputs range from 0 to 255. Their product lies between 0 and 65,025, so it fits in a `UInt16`. The checker also uses upper bounds from preconditions and branches on the current values. Writing `UInt16(width * height)` performs the multiplication at `UInt8` width. The call `area(255, 255)` would then trap at the multiplication, and the checker rejects the termination claim.

---

← [Effects and host interfaces](08-effects-and-host-interfaces.md) · [Contents](README.md) · [Proving a contract](10-proving-a-contract.md) →
