# PostgreSQL SASL framing

Read a server’s SASL mechanism offer and exchange responses using PostgreSQL framing. The caller selects a mechanism and applies its channel-binding policy.

## Contract guarantees

Authentication results identify the wire authentication code and the exact payload span within the caller’s budget. Mechanism traversal returns bounded names in wire order and identifies the list terminator. A successful response write copies the supplied mechanism data unchanged, fits the frame budget, and preserves the destination suffix. Rejection leaves the whole destination intact.

Native vectors check the complete frontend frames. [Contract](postgres_sasl.truss) · [Tests](package.tests)
