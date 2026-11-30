# Bounded min-heap

Use a caller-owned slice as a priority queue. Entries come out in ascending priority, with the smaller value first when priorities tie. Duplicate pairs are allowed. Start with an empty cursor and maintain the live slice through the heap operations.

## Contract guarantees

A successful insertion or removal changes the live count by exactly one. Peek returns the exact head, and pop returns that same head from before the update. Rejection preserves the cursor and backing slice.

Heap order across updates and preservation of all entries as a permutation remain open proof obligations. The native suite checks removal order and retained entries, including tied priorities.

[Contract](heap.truss) · [Native and replay cases](package.tests)

```sh
truss test library/collections/heap
```
