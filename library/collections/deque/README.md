# Counted deque

Use both ends of a bounded queue and index its live values from the front. Keep the deque cursor with its caller-owned backing slice. Every slot can hold any `UInt64`, including zero.

## Contract guarantees

Successful mutations establish the exact cursor change and the slot or value selected, including when the deque wraps. Rejected mutations preserve both the cursor and the backing slice. Reads outside the live range and pops from an empty deque return no value.

On insertion the contract identifies the new value at the selected slot. Native cases check preservation of the other slots.

[Contract](deque.truss) · [Provider proof](inline/package.proof) · [Native cases](package.tests)
