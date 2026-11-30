# Directed acyclic graphs and witness-based reachability

Check whether adding an edge `(u, v)` to a directed graph preserves acyclicity without requiring transitive closure in the proof checker. Callers certify acyclicity in O(E) with a topological rank witness or reject a cycle-creating edge with an explicit directed path witness from `v` back to `u`.

## Contract guarantees

`verify_rank` checks in one O(E) pass that every edge `(sources[e], targets[e])` maps to strictly increasing ranks `rank[sources[e]] < rank[targets[e]]`. Returning `sources.len` establishes `valid_rank(sources, targets, rank)`; a smaller return value identifies the first violating edge index.

`check_edge_fast` checks in O(1) whether a candidate edge `(u, v)` already satisfies `u < rank.len`, `v < rank.len`, and `rank[u] < rank[v]`, allowing callers to accept compatible edges without re-ranking.

`verify_path` checks in O(steps) that a vertex sequence `path[0..steps + 1]` follows valid edges indexed by `step_edges[0..steps]`, establishing `valid_path(sources, targets, path, steps)` when the return value equals `steps`. `verify_path_ranks` and `fill_path_ranks` associate each path vertex with its rank.

`rank_excludes_cycle` proves by induction on path length (`strictly_increasing_chain`) that no nonempty directed path in a validly ranked graph can start and end at the same vertex. `rank_excludes_return_path` proves that when `valid_rank(sources, targets, rank)` and `rank[u] < rank[v]` hold, no directed path in the graph can reach `u` from `v`, certifying that adding `(u, v)` cannot form a cycle.

`compute_topological_rank` (Kahn's algorithm) and `find_cycle_path` (breadth-first search) produce candidate rank and cycle-path witnesses in a caller-provided scratch buffer `work` of length at least `3 * node_count`; callers pass those witnesses to `verify_rank` or `verify_path` to establish the formal predicates.

[Contract](dag.truss) · [Inline provider](inline/inline_dag.truss) · [Would-cycle fixture](tests/would-cycle/main.truss) · [Unverified-rank rejection](tests/would-cycle/unverified-rank/main.truss)
