# 11. Generics, storage, and collections

Type parameters let one declaration work with several concrete types. The compiler specializes native code for each set of concrete type arguments. Those types determine layout and whether fields or elements can be copied or have to move. A published generic proof can cover the operation before specialization. [Reusing proofs](13-reusing-proofs.md)

## Parameterize a record and a function

Create a package and save the example below as `main.truss` in that directory.

```sh
work=$(mktemp -d)
printf '%s\n' 'package "generic-pairs" {}' > "$work/package.truss"
```

```truss
record Pair<First, Second> {
    first: First,
    second: Second,
}

function choose<Value>(preferred: Value, fallback: Value, use_preferred: Bool) -> Value {
    if use_preferred { preferred } else { fallback }
}

function main() -> UInt8 {
    let pair: Pair<UInt16, Bool> = Pair {
        first: choose<UInt16>(400, 200, true),
        second: true,
    }
    if pair.first == 400 and pair.second { 0 } else { 1 }
}
```

```sh
truss lock --offline "$work"
truss run "$work"
```

The annotation determines the concrete `Pair` type. `choose<UInt16>` explicitly supplies the type argument for the function call. This instantiation is for copyable integers. An instantiation that handles owned resources must satisfy the ownership and cleanup rules for those resources, including accounting for values on every branch.

## Require an integer type

A function can constrain an integer type parameter with `Integer` or `UnsignedInteger`. `Integer` accepts the signed and unsigned 8-, 16-, 32- and 64-bit types. `UnsignedInteger` accepts the unsigned types. A provider uses the same bounds as its contract, with its own choice of binder names.

```truss
function same<Value: Integer>(first: Value, second: Value) -> Bool {
    first == second
}
```

`same<Int32>` and `same<UInt16>` both satisfy the bound. In the standard library, `ScalarKeys.equal` uses `Integer`, and `ScalarKeys.hash` uses `UnsignedInteger` so it can return the key as `UInt64`. Each provider's `package.proof` covers all the widths its contract admits. [ScalarKeys contract](../../library/collections/scalar-keys)

## Require equality

`Equatable` admits integers, `Bool`, and enums whose variants carry no values. Use `==` and `!=` with values of the same type. Use an integer bound when the operation needs numeric ordering or arithmetic.

```truss
function same_key<Key: Equatable>(first: Key, second: Key) -> Bool {
    first == second
}
```

`Map.find`, `Map.lookup`, and `Map.insert` require `Equatable` keys. Their value parameter remains generic. A slice of map entries requires copyable record elements. The proof checker uses that requirement to check lookup and insertion at the generic type level. [Map contract](../../library/collections/map)

## Allocate for a length known at runtime

An array owns a fixed number of elements. Use `Storage<Element>` when you need capacity determined at runtime. Its `capacity` counts slots and its `len` counts initialized elements in the live prefix. A fresh `allocate<Element>(capacity)` returns empty storage or an `AllocationError`. Even if the underlying pages are zero-filled, slots become live when you initialize them with valid values.

Append with `try_initialize_next` to recover the input value if the storage is full. For copyable elements, `initialize_next` returns a boolean. `pop_initialized` removes and returns the last element as `Some(value)` and returns `None` for empty storage. A slice borrowed from copyable storage covers its live prefix. End the borrow before moving or growing the storage.

## Grow a vector

The `Vec` library contract adds allocation and growth over `Storage<Element>`. This package gets a vector of `UInt16`, grows it, and removes the last value. Create a new directory with `work=$(mktemp -d)` and save this as its `package.truss`.

```truss
package "vector-words" {
    requires Vec from "truss/collections/vec" version "1.0.0"
    bind Vec to provider "truss/collections/vec/inline" version "1.0.0"
}
```

Save the program as `main.truss` in the same directory.

```truss
function matches_input(values: &Slice<UInt16>) -> Bool effects { read(values) } {
    values.len == 2 and values[0] == 41 and values[1] == 87
}

function exercise() -> Result<UInt8, AllocationError>
    imports V = Vec
    effects { host_io }
{
    let mutable values = try V.with_capacity<UInt16>(2)
    if initialize_next(values, 41) == false or initialize_next(values, 87) == false {
        release_storage(values)
        return Success(1)
    }

    let mutable grown = match V.grow<UInt16>(values, 4) {
        Success(next) => next,
        Error(failure) => {
            release_storage(failure.original)
            return Error(failure.reason)
        },
    }
    defer release_storage(grown)
    if grown.capacity < 4 or matches_input(&grown) == false { return Success(2) }
    match pop_initialized(grown) {
        Some(value) => if value == 87 and grown.len == 1 { Success(0) } else { Success(3) },
        None => Success(3),
    }
}

function main() -> UInt8 effects { host_io } {
    match exercise() { Success(code) => code, Error(_) => 4 }
}
```

```sh
truss lock --offline "$work"
truss run "$work"
```

`V.grow` takes ownership of `values`. When the current capacity already meets the minimum, the only permitted result is success with the same allocation and capacity. If additional capacity is needed and allocation fails, the error arm returns the original storage allocation and the reason. The caller can release the storage or keep it and retry later. The deferred release in this example runs after the last pop. When storage holds resource owners, move them out and account for them before releasing the empty storage. `V.close_empty` requires `len == 0`. [Vec contract](../../library/collections/vec/vec.truss) · [Typed storage](../compiler/front-end.md#typed-storage-and-ownership-facts)

To move a batch of initialized elements between storage owners, use `transfer_initialized`. It appends the source prefix in order and empties the source. The owners must be distinct and have the same element type. If the destination has too little spare capacity, both owners are preserved.

## Read collection guarantees

The public `grow` contract includes `same_elements` in both postconditions. A function that attempts an optional reservation can return the storage from either branch and prove that its client gets the original elements in order.

```truss
function grow_or_keep(values: Storage<UInt16>, minimum: UnsignedWord) -> Storage<UInt16>
    imports V = Vec
    effects { host_io }
    ensures same_elements(result, old(values))
        and (if minimum <= old(values.capacity) {
            result.capacity == old(values.capacity) and same_allocation(result, old(values))
        } else { true })
{
    match V.grow<UInt16>(values, minimum) {
        Success(grown) => grown,
        Error(failure) => failure.original,
    }
}
```

Add this function to the package and run `truss check "$work"`. The proof follows from the two public postconditions. The conditional clause lets a client rely on allocation identity when its reservation already fits.

The standard library also includes [Map](../../library/collections/map/map.truss) for supported scalar and payload-free keys and [Sort](../../library/collections/sort/sort.truss) for unsigned and byte keys. Sort includes checked access bounds, termination, and exact byte-key prefix comparison. The full sorting order and permutation properties are exercised in tests. See the [standard library reference](reference-library.md) for the available interfaces.

---

← [Proving a contract](10-proving-a-contract.md) · [Contents](README.md) · [Testing Truss programs](12-testing.md) →
