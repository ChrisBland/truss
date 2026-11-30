# 4. Records, enums, and matching

A record groups named fields. An enum represents one of several alternatives, each with its own payload. Together they let a function return an outcome that its caller can handle directly.

## Records

Declare a record by listing its fields and their types. A record literal can give fields in a different order by name. Its expected type comes from the binding, argument, or result context. Use `position.row` to read a field. A mutable record binding permits assignment to its writable fields.

Records have nominal types. A function that takes `Position` expects that declaration's type, even if another record has the same fields in the same order. Package imports can qualify record types, as in `Net.Address`. Package identity and visibility are covered in [chapter 7](07-packages-and-providers.md).

## Enums and matches

A variant can carry a payload such as a record or an error code. `match` covers each variant and gives its arm access to that variant's payload. A pattern such as `Found(position)` names the payload. `UnknownTag(_)` discards the integer payload. For payloads that own resources, the match must account for that ownership. [Ownership and borrowing](05-ownership-and-borrowing.md)

Copy this program into `main.truss` in a dependency-free package. It decodes a tagged position and checks the expected field values.

```truss
record Position { row: UInt8, column: UInt8 }
enum PositionReading { Missing, Found(Position), UnknownTag(UInt8) }

function decode(tag: UInt8, row: UInt8, column: UInt8) -> PositionReading {
    if tag == 0 {
        PositionReading.Missing
    } else if tag == 1 {
        Found(Position { column: column, row: row })
    } else {
        UnknownTag(tag)
    }
}

function main() -> UInt8 {
    match decode(1, 12, 9) {
        Missing => 1,
        Found(position) => if position.row == 12 and position.column == 9 { 0 } else { 2 },
        UnknownTag(_) => 3,
    }
}
```

From the package directory, `truss run .` exits with status zero. Change the tag in `main` from `1` to `0` to exercise `Missing`. A tag of `2` exercises `UnknownTag`. Each choice goes through a different arm with its own exit status. Delete the `Missing` arm and run `truss check .` to see the exhaustiveness check.

When the enclosing expression needs a value, every arm that completes normally supplies the same type. A payload-free enum such as `enum Direction { Input, Output }` can also use `==` or `!=` to compare values of the same enum type. For enums with payloads, use a match to inspect the active payload and compare any fields relevant to the operation.

## Use a type to remove a decision

The coordinates in the example exist only in `Found`. Code handling `Missing` has no coordinates to validate, and code handling `UnknownTag` gets the original tag for a diagnostic. A record with separate `has_value` and `position` fields would require callers to track that relationship themselves. Choosing the enum makes the relationship part of the type.

`Option` and `Result` use the same pattern for common forms of absence and failure. [Errors and cleanup](06-errors-and-cleanup.md)

---

← [Values, functions, and control flow](03-values-and-control-flow.md) · [Contents](README.md) · [Ownership, borrowing, and slices](05-ownership-and-borrowing.md) →
