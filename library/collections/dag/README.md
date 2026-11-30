# Directed acyclic graphs and witness-based reachability

Check whether a directed graph is acyclic or whether adding an edge `(u, v)` preserves acyclicity without requiring transitive closure in the proof checker. Callers certify acyclicity in O(E) with a topological rank witness or reject a cycle-creating edge with an explicit directed path witness from `v` back to `u`.

## Contract guarantees

`verify_rank` checks in one O(E) pass that every edge `(sources[e], targets[e])` maps to strictly increasing ranks `rank[sources[e]] < rank[targets[e]]`. Returning `sources.len` establishes `valid_rank(sources, targets, rank)`; a smaller return value identifies the first violating edge index.

`check_edge_fast` checks in O(1) whether a candidate edge `(u, v)` already satisfies `u < rank.len`, `v < rank.len`, and `rank[u] < rank[v]`, allowing callers to accept compatible edges without re-ranking.

`verify_path` checks in O(steps) that a vertex sequence `path[0..=steps]` follows valid edges indexed by `step_edges[0..steps]`, establishing `valid_path(sources, targets, path, steps)` when the return value equals `steps`. `fill_path_ranks` and `verify_path_ranks` materialize and verify `path_has_ranks` (needed by the portable scoped quantifier fragment for induction over path ranks).

`rank_excludes_cycle` proves by induction on path length (`strictly_increasing_chain`) that no nonempty directed path in a validly ranked graph can start and end at the same vertex. `rank_excludes_return_path` (and its `is_edge_cycle_witness` corollary `rank_excludes_edge_cycle`) prove that when `valid_rank(sources, targets, rank)` and `rank[u] < rank[v]` hold, no directed path in the graph can reach `u` from `v`, certifying that adding `(u, v)` cannot form a cycle.

`compute_topological_rank` (existing graph) and `compute_topological_rank_with_edge` (graph plus candidate edge `(u, v)`) run Kahn's algorithm, and `find_cycle_path` runs breadth-first search returning `Option<UInt64>` (`Some(0)` for self-loops `u == v`, `None` when no path is found). Both witness generators take a caller-provided scratch buffer `work` of length at least `3 * node_count` and run in O(V · E) time over flat edge lists. Because the generators intentionally carry no completeness postconditions, callers certify outputs with `verify_rank` or `verify_path` and handle the inconclusive case if neither produces a verified witness.

[Contract](dag.truss) · [Inline provider](inline/inline_dag.truss) · [Would-cycle fixture](tests/would-cycle/main.truss) · [Unverified-rank rejection](tests/would-cycle/unverified-rank/main.truss)
