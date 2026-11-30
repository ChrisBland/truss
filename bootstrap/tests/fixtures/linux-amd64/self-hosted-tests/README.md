# Native self-hosted amd64 test dispatch

The fixture uses locked packages to exercise native run, strict proof
replay, source check, and expected postcondition rejection. It checks
case paths, the target-specific proof cache and baseline, selection of a
single changed case in both affected modes, and failure on a missing amd64
lock or nonzero child exit.

```sh
sh bootstrap/tests/fixtures/linux-amd64/self-hosted-tests/check.sh \
    "$AMD64_SELF_HOSTED" "$CACHED_LINUX_IMAGE"
```

The runner uses a local cached Linux image with networking disabled and a
read-only compiler mount. An optional third compiler argument records the
previous target gate while checking that test paths already agreed. In an
ARM64 guest with amd64 translation, the same compiler also runs the ARM64
suite and checks that the two baseline files are independent. The native
amd64 assertion runs the compiler ELF and its generated child image.
