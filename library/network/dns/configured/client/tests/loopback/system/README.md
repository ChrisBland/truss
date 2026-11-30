# System resolver discovery fixture

Check that the system resolver path yields a counted configuration snapshot and that a lookup uses the discovered server and search suffix. Explicit-path checks cover symlink refusal, capacity, and malformed files. The expiry case verifies that no addresses are published.

Linux uses a private chroot with a controlled `/etc/resolv.conf` symlink and loopback only. Darwin runs the deterministic cases with a temporary provider copy pointed at the fixture, and probes the real default file when it resolves to a regular file. [Configuration source](../../../../../resolver-config/source/README.md)

```sh
sh check.sh aarch64-apple-darwin BOOTSTRAP SELF_HOSTED
sh check.sh aarch64-unknown-linux-gnu BOOTSTRAP SELF_HOSTED LOCAL_ARM64_IMAGE_ID
```
