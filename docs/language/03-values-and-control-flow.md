# 3. Values, functions, and control flow

A Truss program starts at `main() -> UInt8`. The entry function must be concrete and parameterless and cannot declare a precondition. A function can produce a value at the end of its body or leave early with `return`. The value returned by `main` becomes the process exit status.

## Bindings and types

`let` introduces a binding. The type can come from an annotation, a function signature, or another expression. Use `let mutable` when the binding will be assigned again. A package-level `const` defines a named value evaluated during compilation. Use `//` for a line comment.

The built-in scalar types include `Bool` and fixed-width integers. The unit type `()` has one value, also written `()`. It is the return type when a function performs an action without producing data.

`Int8`, `Int16`, `Int32`, and `Int64` are signed. `UInt8`, `UInt16`, `UInt32`, and `UInt64` are unsigned. `SignedWord` and `UnsignedWord` use the target's word width, which is 64 bits on arm64 macOS. A context such as `let count: UInt16 = 3` determines the type of the literal. An annotation is particularly useful when the width is part of a protocol or a computation.

Use an explicit conversion when changing width or signedness. For example, `UInt16(count)` puts `count` into the range of a `UInt16`. The conversion traps if the value falls outside that range. Arithmetic operands have the same type, so a calculation combining an eight-bit field and a sixteen-bit length must choose the width before the calculation.

## Integer operations

Ordinary arithmetic traps on overflow. Division and `modulo` trap on zero divisors. Signed division uses a nonnegative remainder. For example, `-7 / 3` is `-3` and `-7 modulo 3` is `2`, since `-7 == 3 * -3 + 2`. The division of `Int8(-128)` by `-1` traps because the quotient is outside `Int8`. The corresponding remainder is `0`.

A typical function can compile with bounds and overflow checks that run when it executes. To require the compiler to establish that a computation completes without such a trap for every admitted input, give the function a `terminates` clause and prove the operation's bounds from its preconditions and control flow. [Writing contracts](09-writing-contracts.md)

| Intent | Operation |
| --- | --- |
| Compute a value that must fit | Ordinary arithmetic such as `a + b`, or a conversion such as `UInt16(value)` |
| Handle failure explicitly | `checked_add`, `checked_subtract`, `checked_multiply`, `checked_negate`, `checked_divide`, `checked_modulo`, or `checked_convert<Destination>` |
| Keep the low bits at the operand width | `wrapping_add`, `wrapping_subtract`, `wrapping_multiply`, or `wrapping_negate` |
| Interpret the same bits at the same width | `reinterpret_bits<Destination>` |

Checked operations return a `Result` with an `ArithmeticError` on failure. Wrapping operations are useful when the low bits are the desired output, as in some hashing algorithms. A bit reinterpretation keeps the bit pattern, so `reinterpret_bits<Int8>(UInt8(255))` yields `-1`.

The bitwise operations are `bitwise_and`, `bitwise_or`, `bitwise_xor`, and `bitwise_not`. `shift_left` and `shift_right` take an `UnsignedWord` count and trap if it is at least the width. Left shift discards bits beyond that width. Right shift preserves the sign of a signed input and fills with zeros for an unsigned input.

The following program checks signed division, wrapping arithmetic, and the error returned by a checked addition. Use the dependency-free package setup from [chapter 1](01-getting-started.md) and put the listing in `main.truss`.

```truss
function main() -> UInt8 {
    let sample: Int8 = -7
    if sample / 3 != -3 or sample modulo 3 != 2 { return 1 }

    let high: UInt8 = 255
    if wrapping_add(high, 1) != 0 { return 2 }
    if reinterpret_bits<Int8>(high) != -1 { return 3 }

    match checked_add(high, 1) {
        Success(_) => 4,
        Error(reason) => if reason == ArithmeticError.Overflow { 0 } else { 5 },
    }
}
```

## Branches and loops

An `if` condition is a `Bool`. If the branch expression supplies an enclosing value, both branches supply the same type. A `while` loop repeats its body while the condition holds. The loop's updates must target mutable bindings.

`and` and `or` evaluate the right operand only if evaluating it can change the result. This lets a left-hand guard establish the conditions needed by the right-hand side. For example, `input.len > 0 and input[0] == 10` only reads the first element of a nonempty slice.

Truss evaluates call arguments left to right. An indexed assignment establishes its destination and checks its bounds before evaluating the value to store. This matters if evaluating that value can perform an effect or exit early.

Replace the previous listing with this program to count complete newline-delimited records. The final partial record contributes zero to the count.

```truss
const SEPARATOR: UInt8 = '\n'

function count_records(input: &Slice<UInt8>) -> UnsignedWord
    effects { read(input) }
{
    let mutable at: UnsignedWord = 0
    let mutable count: UnsignedWord = 0
    while at < input.len {
        if input[at] == SEPARATOR { count = count + 1 }
        at = at + 1
    }
    count
}

function main() -> UInt8 {
    let sample = "ready\nrunning\nincomplete"
    if count_records(&sample) == 2 { 0 } else { 1 }
}
```

Run `truss run .` from the package directory. Both programs exit with status zero for the supplied inputs. Try adding `\n` after `incomplete` inside the string literal and changing the expected count to three. For a type error, give the index in `count_records` the type `UInt8` and run `truss check .`. The loop condition mixes `UInt8` with `input.len`, an `UnsignedWord`. A slice index also requires `UnsignedWord`.

[Writing proofs for loops and bounds](10-proving-a-contract.md)

---

← [Project — Check a binary frame](02-binary-frame.md) · [Contents](README.md) · [Records, enums, and matching](04-records-and-enums.md) →
