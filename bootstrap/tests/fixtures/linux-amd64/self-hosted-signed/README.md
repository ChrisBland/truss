# Self-hosted amd64 signed integers

Checked core carries integer width and signedness. The amd64 emitter stores
canonical low bits in each scalar slot and sign-extends for signed
comparison, arithmetic, conversion, and right shift. Ordinary checked
operations trap on overflow, invalid conversion, or a zero divisor.
Reinterpretation uses the same bits at equal width, and wrapping operations
keep the low bits of the result.

Signed division uses x86 signed division followed by correction when the
remainder is negative. The corrected pair satisfies
`dividend = quotient * divisor + remainder` with
`0 <= remainder < abs(divisor)`. Minimum Int64 divided by minus one
overflows, while the corresponding remainder is zero. The checked
intrinsics return two scalar slots, the Result tag followed by either
the value or the arithmetic error reason. Guards consume the operands
before taking either result path.

```sh
sh bootstrap/tests/fixtures/linux-amd64/self-hosted-signed/check.sh \
    "$TRUSS_BOOTSTRAP" "$TRUSS_SELF_HOSTED" "$CACHED_AMD64_LINUX_IMAGE"
```

Use Darwin ARM64-hosted compilers. The cached amd64 image is optional.
The packages use the ordinary locked source check, build, and strict replay.
A false signed subtraction postcondition exercises source rejection on
both compilers. The scalar fixture executes all 65,279 valid signed byte
dividend and nonzero divisor pairs, checks wide signed boundaries and
compares casts, signed comparisons, left and arithmetic right shifts,
bitwise operations, and wrapping. The ten trap programs cover narrow and
wide overflow, zero division, and conversions that fail at either signed
boundary.

The Rust bootstrap independently links and verifies its amd64 scalar,
trap, and checked Result references. The checked Result fixture also runs
through the Rust bootstrap's Darwin backend. Both stages compare each
amd64 image with its strict-replay rebuild. The optional offline runtime
can use an amd64 translator, so results should state the actual engine
architecture.
