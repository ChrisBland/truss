# PostgreSQL cancellation framing

Turn the BackendKeyData from an authenticated PostgreSQL session into the request sent over a separate connection to the same verified server. Treat the key as a session secret and enable extended keys only after negotiating protocol 3.2. The original session’s response determines whether the command was interrupted.

## Contract guarantees

A ready result identifies the exact key span in the supplied frame. A successful write produces the CancelRequest header and copies the key payload byte for byte. It leaves bytes after the request untouched. A rejected write leaves the entire destination intact. [Contract](cancel_wire.truss)
