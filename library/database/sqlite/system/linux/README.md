# ARM64 Linux SQLite provider

Use the shared SQL lifecycle with an in-memory or file-backed SQLite database. Pass `:memory:` or a nonempty file path with one final NUL. The driver admits up to 64 parameters, 16 columns, and 4,095 bytes per text or blob cell. It publishes a row only after capturing its values and distinguishes NULL from an empty value. [SQL contract](../../../sql/sql.truss)

The bootstrap publishes with `build-native --linux-sqlite-shared` using the pinned SQLite libraries. The self-hosted compiler builds a private qualification image. Live tests check that committed rows survive closing and reopening and that rolled-back rows remain absent. [Linking, fixtures, and SQLite premises](../../../../../CONTRIBUTING.md#scoped-linux-sqlite-linking)
