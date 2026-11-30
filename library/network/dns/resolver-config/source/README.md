# Resolver configuration source

Read a bounded resolver configuration snapshot from a regular file. Use the explicit-path operation for an application-chosen file, or the system operation for the platform’s trusted `/etc/resolv.conf`. The explicit path refuses a final symlink. The system path follows administrator-managed links.

## Contract guarantees

A successful load reports a count that fits in scratch. The provider distinguishes an exact fit from overflow and closes the file before reporting success. The first-server operation checks the complete snapshot before returning a bounded span and a typed numeric address.

A coherent snapshot requires stable file contents during the read. The proof relies on returning file operations and finite runs of interruptions. The compatibility file supplies default unicast settings. Per-interface and per-domain resolution require platform resolver APIs. [Public contract](resolver_config_source.truss) · [Explicit-path fixture](check.sh) · [System discovery fixture](../../configured/client/tests/loopback/system/README.md)
