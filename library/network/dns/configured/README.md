# Configured DNS policy

Turn a resolver configuration snapshot into a lookup plan. The plan gives the client a server order, search candidates, and per-attempt timeouts. Rotation and search precedence follow the snapshot. Keep the plan paired with those unchanged bytes. [Configuration source](../resolver-config/source/README.md)

## Contract guarantees

An accepted plan stays within the profile of 4,096 snapshot bytes, three numeric servers, and six search suffixes. A candidate name fits within 254 bytes and is confined to the reported destination prefix. A failure leaves the destination untouched, and a short buffer reports the required capacity.

Each attempt deadline is exactly the earlier of the configured timeout from now and the caller’s overall deadline. The calculation checks expiry without wrapping. [Public contract](dns_configured.truss) · [Configured client](client/README.md)
