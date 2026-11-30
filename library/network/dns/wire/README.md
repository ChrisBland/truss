# DNS messages

Encode an Internet-class DNS question or read fields and records from a wire message. Resource data stays available as a span of the original packet, including for record types the caller does not recognize. [DNS message format](https://www.rfc-editor.org/rfc/rfc1035.html#section-4.1)

## Contract guarantees

Successful parsing returns exact scalar fields and advancing cursors within the message. A record’s data span fits in the packet. The provider follows bounded backward name pointers. Proofs of pointer provenance and expanded-name equality remain open.

A successful query write preserves bytes after the reported prefix. Invalid hostnames and insufficient capacity leave the destination untouched. The provider accepts ASCII hostname labels and a terminal dot. [Public contract](dns_wire.truss) · [Reply matching](../exchange/README.md)
