# SQLite key-value tool

`sqlite-tool` opens a file-backed database, binds keys and values as UTF-8 text, and checks statement finalization and database close. Run each command from a separate process to exercise reopening the file. The same manifest selects the system SQLite variant for Darwin and the pinned local SQLite profile for Linux. [Linux qualification](linux/README.md)

```sh
truss build --offline programs/sqlite-tool
tool=programs/sqlite-tool/build/aarch64-apple-darwin/sqlite-tool
directory=$(mktemp -d)
database="$directory/entries.sqlite"
"$tool" "$database" init
"$tool" "$database" put "key's name" "original"
"$tool" "$database" rollback "key's name" "discard this update"
"$tool" "$database" get "key's name"
```

`init` creates the table if needed. `put` commits an insert or update. `rollback` performs the same write in a transaction and deliberately rolls it back. `get` writes the exact stored value to stdout without a newline. An absent key exits with status 3 and empty output. Usage errors exit with status 2. Database, binding, and output failures exit with status 1. Keys, values, and host file paths supplied through argv fit within 4,095 bytes each. The output buffer admits returned values up to 4,096 bytes.

```sh
truss test programs/sqlite-tool
```

The Truss source check bounds the value copy and tracks resource ownership across success, failure, and rollback. The restart fixture reopens a temporary file for each operation and checks that the committed value survives a rolled-back update and an invalid UTF-8 bind. The linked SQLite check establishes the adapter identities and ABI. Commit, rollback, and storage behavior rely on SQLite and the host filesystem, including the storage device honoring SQLite's durability settings. [SQLite provider scope](../../library/database/sqlite/README.md)
