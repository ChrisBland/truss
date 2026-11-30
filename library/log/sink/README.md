# Standard log streams

Send a complete log record to stdout or stderr. Choose stderr when stdout carries program output. Supply a nonempty record of at most 8,192 bytes ending in LF. Use the structured formatter when the record needs escaping. [Structured logging](../structured/README.md)

## Contract guarantees

A delivered result accounts for the full record. If the host fails after accepting part of it, the result counts the accepted prefix. Use that count when deciding what to retry. Separate processes can interleave writes, and a closed pipe can trigger the process’s default signal behavior. The host must supply the counted write semantics and return control. [Contract](log_sink.truss) · [Files writes](../../io/files/files.truss)

```sh
truss test library/log/sink
sh library/log/sink/check.sh /path/to/bootstrap/log-delivery /path/to/self-hosted/log-delivery
```
