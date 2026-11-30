# Configured DNS loopback fixture

Run the published configured DNS client against local responders. The fixture exercises reply matching, rotated resolver failover, search suffixes, TCP retry after truncation, and CNAME follow-up. It also checks destination preservation on expiry and rejection. [Configured client](../../README.md) · [System discovery fixture](system/README.md)

Run the script from this directory. Use the exact ID of an already cached ARM64 runner for Linux. Both targets use loopback only.

```sh
sh check.sh aarch64-apple-darwin BOOTSTRAP SELF_HOSTED
sh check.sh aarch64-unknown-linux-gnu BOOTSTRAP SELF_HOSTED LOCAL_ARM64_IMAGE_ID
```
