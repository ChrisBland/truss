# Unicode lowercasing and uppercasing

Convert UTF-8 text using Unicode 16.0.0 default case mappings. A character can expand into several scalars, and the lowercase form of Greek capital sigma depends on its context. Use whole-string conversion when that context matters.

## Contract guarantees

Mapping an isolated valid scalar returns one to three valid scalars. For a complete string, success copies the staged conversion into the destination prefix and preserves the suffix. Invalid UTF-8 or insufficient space leaves the destination untouched. The staging buffer is separate and may change even on rejection.

Native vectors check the Unicode mappings, including expansions and contextual sigma. Agreement with the Unicode tables for arbitrary strings remains an open proof obligation.

[Contract](casing.truss) · [Unicode default case conversion](https://www.unicode.org/versions/Unicode16.0.0/core-spec/chapter-3/) · [Unicode data license](../inline/UNICODE-LICENSE.txt)

```sh
truss test library/text/unicode/case
```
