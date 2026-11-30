# DNS resolver session policy

Coordinate retries, TCP fallback, and aliases for a DNS query to a specific numeric resolver. The caller supplies the exact question, transport observations, and monotonic time. The configured client supplies those inputs for a live lookup. [Configured DNS client](../configured/client/README.md)

## Contract guarantees

A reply that yields addresses, an alias, or a TCP retry must match the configured peer and be observed before the same absolute deadline. A follow-up consumes the shared alias budget only when a new question is staged. Carry the budget and deadline across the exchange, including TCP fallback.

Successful publication gives a bounded address count and preserves the destination after those addresses. Rejected publication leaves the whole destination untouched. Use the accepted window with the same unchanged packet. [Public contract](dns_resolver.truss) · [Alias chain fixture](tests/chain/main.truss)
