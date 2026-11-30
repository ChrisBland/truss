# Configured DNS client

Look up IPv4 or IPv6 addresses using an explicit resolver configuration or the platform’s default configuration file. The client follows the configured server and search order, retries a matched truncated UDP response over TCP, and follows aliases within the original deadline and hop budget.

## Contract guarantees

Success publishes a counted address prefix and preserves the rest of the destination. The count is bounded by the requested limit and by 32 addresses. The alias count is bounded by the requested limit and by eight aliases. Every failure leaves the destination untouched, including expiry, malformed replies, and insufficient space.

The client checks the deadline before discovery and during lookup. Discovery relies on returning filesystem operations. Network, time, and entropy behavior come from the selected platform providers. [Public contract](dns_client.truss) · [Configuration source](../../resolver-config/source/README.md) · [Loopback fixture](tests/loopback/README.md)
