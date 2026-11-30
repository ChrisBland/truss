# Unicode canonical normalization

Put canonically equivalent UTF-8 strings into the same form. NFD decomposes scalars and orders combining marks. NFC also composes eligible pairs. Both use Unicode 16.0.0, including algorithmic Hangul composition and decomposition. [Unicode normalization](https://www.unicode.org/reports/tr15/tr15-56.html)

## Contract guarantees

Success copies the exact staged result and preserves the destination suffix. Invalid UTF-8 or insufficient space leaves the destination untouched. Once staging succeeds, a short destination reports the required output length. Supply distinct views for input, output, scalar scratch, and byte staging. The scalar scratch needs two words per fully decomposed scalar.

The native reference checks both forms against the committed Unicode vectors, including all official normalization test rows. A general proof of the normalized byte sequence for arbitrary input remains open.

[Contract](normalization.truss) · [Reference runner](check-reference.sh) · [Table generator](tools/generate.py) · [Unicode data license](../inline/UNICODE-LICENSE.txt)

```sh
truss test library/text/unicode/normalization
sh library/text/unicode/normalization/check-reference.sh C0 C2 LOCAL_ARM64_RUNNER_IMAGE_ID
```
