# OwningMap table interface

Import `OwningMap` and select a provider in the package manifest. The table stores 64-bit keys and values. The linear provider scans its rows. The hash provider maintains a bucket index inside the table.

```truss
package "table-example" {
    requires OwningMap from "truss/collections/owning-map" version "1.0.0"
    bind OwningMap to provider "truss/collections/owning-map/hash" version "1.0.0"
}
```

```truss
function main() -> UInt8 imports M = OwningMap effects { host_io } {
    let empty = match M.empty() {
        Success(table) => table,
        Error(_) => { return 1 },
    }
    let table = match M.put(empty, 7, 42, 16) {
        Added(next) => next,
        Replaced(next, _) => { M.close(next); return 2 },
        PutFailed(next, _) => { M.close(next); return 3 },
    }
    let found = M.lookup(&table, 7)
    M.close(table)
    match found { Some(value) => if value == 42 { 0 } else { 4 }, None => 5 }
}
```

`lookup` borrows the table. `put` and `remove` take ownership and return a usable table on every outcome. A replacement returns the prior value, even when a new key would exceed the entry limit. A failed insertion preserves the previous bindings. Call `close` to release the table. [Contract](owning_map.truss) · [Native test client](tests/table/fixture.truss)

In a function that starts with a known binding, `has(table, key, value)` records that fact in the proof. Apply `preserved(next, old(table), key, value)` after a failed insertion. After a successful edit, `kept_other` carries a known binding for a different key to the returned owner. The selected provider checks these lemmas against its own representation. [Caller proof](tests/table/fixture.truss)

To use the linear provider, select `truss/collections/owning-map/linear` at the same provider release. Approve the new package lock before building. The caller proof depends on the public contract. [Provider swap and replay](../../../docs/language/13-reusing-proofs.md)
