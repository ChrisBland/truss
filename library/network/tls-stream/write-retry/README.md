# TLS write retries

Keep a blocked TLS write tied to the same bytes, session, and absolute deadline. Give each session a dedicated buffer for offers up to 4 KiB. Retain its address and bytes until the write commits or the session retires.

## Contract guarantees

Preparation copies the exact offered bytes, preserving the buffer suffix. A second preparation while the write is outstanding leaves the pending offer intact. Readiness reports retain its count and deadline and select the direction needed for retry. Only acknowledgement of the entire offer commits it. Advance the application cursor only after that commit.

The caller must report the backend's actual result and keep the original offer alive. A backend that acknowledges partial writes needs separate accounting. [Contract](tls_write_retry.truss) · [Package cases](package.tests)
