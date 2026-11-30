# Matched DNS replies

Match an A or AAAA reply against the exact question your client sent. This package checks the transaction ID, flags, and echoed question, then identifies the relevant addresses or a CNAME target. The transport must check the source endpoint before calling it. [Reply matching standard](https://www.rfc-editor.org/rfc/rfc5452.html#section-9.1)

## Contract guarantees

An accepted reply gives a bounded answer window or a bounded alias continuation. Address iteration advances within that window and returns typed IPv4 or IPv6 values. Use the returned window with the same immutable packet.

A follow-up question has a different transaction ID and is confined to the reported output prefix. Invalid input or an insufficient destination leaves the destination untouched. The provider detects repeated names within a reply and stops after eight aliases. [Public contract](dns_exchange.truss) · [Resolver policy](../resolver/README.md)
