# Byte assertions

Compare actual and expected bytes in tests. A failed comparison tells you where the bytes first differ and gives both values, or reports which view ran out first. This works for binary data as well as text.

## Contract guarantees

An equality result establishes identical lengths and contents. A mismatch certifies that all earlier bytes agree and the reported bytes differ. An early end certifies that the shorter view matches the corresponding prefix of the longer one.

[Contract](test_assertions.truss) · [Native and replay cases](package.tests)

```sh
truss test library/testing/assertions
```
