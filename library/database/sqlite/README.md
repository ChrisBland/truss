# SQLite

Open a private in-memory SQLite database and prepare one statement at a time. Use this native capability when you need the basic database and statement lifecycle. The query package adds file-backed databases, parameter binding, and row access. [SQLite queries](query/README.md)

## Contract guarantees

Preparing a statement transfers database ownership to the returned statement object, even when SQLite rejects the SQL. Finalizing consumes that object and returns the database, so the caller can prepare again or close it. The native binding accepts exactly one statement covering the entire supplied SQL span.

The ARM64 macOS provider uses the system SQLite library. The ARM64 Linux provider uses the locked native SQLite bundle. The checked adapters depend on SQLite honoring the handle lifetimes and input and output extents. [Contract](native/sqlite_native.truss) · [Linux linking and premises](../../../CONTRIBUTING.md#scoped-linux-sqlite-linking)

```sh
suite=library/database/sqlite/native
truss test "$suite"
truss-bootstrap test "$suite"

fixture="$suite/tests/prepare-lifecycle"
truss build "$fixture"
truss-bootstrap verify "$fixture" --host \
    --image "$fixture/build/aarch64-apple-darwin/sqlite-prepare-lifecycle"
```
