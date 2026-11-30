# Regular expressions

Search strict UTF-8 text for a pattern. Matches are byte ranges at scalar boundaries. The earliest start wins, and at that start the longest match wins. Search checks the full input for malformed UTF-8, including text after a match.

## Contract guarantees

Compilation establishes a bounded program extent and diagnostics use byte offsets. Failed compilation can leave partial data in the program buffer. A reported match has ordered endpoints within the input. Program storage and search scratch are caller-owned and have separate capacity errors. Keep the compiled prefix intact for repeated searches and provide eight scratch words per instruction.

Native cases check leftmost-longest matching and scalar boundaries. Equivalence of the compiled automaton to the grammar and the per-boundary work bound remain open proof obligations.

## Pattern syntax

Patterns support alternation, grouping, `*`, `+`, `?`, whole-input anchors, character classes, and scalar ranges. A dot matches any scalar, including a newline. `\d` and `\s` use Unicode 16.0.0 decimal digits and whitespace. The grammar excludes backreferences, lookaround, and counted repeats.

[Contract](regexp.truss) · [Native and replay cases](package.tests)

```sh
truss test library/text/regexp
```
