# Fixed-scale decimals

Read and write base-10 values without floating-point rounding. A decimal has a signed 64-bit coefficient and a scale from 0 to 18. The scale preserves the fractional width, so `-12.3400` has coefficient `-123400` and scale `4`.

## Contract guarantees

Parsing distinguishes malformed syntax, excess precision, and coefficient overflow, with bounded diagnostic offsets. An invalid scale or a short destination leaves the output untouched. A short destination reports the required capacity, and a successful write preserves the suffix. A 22-byte destination is sufficient for any admitted scale.

Native vectors check the numeric value and exact spelling. Complete byte-for-byte parse and format correspondence remains an open proof obligation.

[Contract](decimal.truss) · [Native and replay cases](package.tests)

```sh
truss test library/encoding/decimal
```
