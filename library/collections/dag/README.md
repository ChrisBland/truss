# Directed acyclic graphs and witness-based reachability

To decide whether to add an edge `(u, v)`, a caller can certify that all edges point forward in a topological ordering, or show a path from `v` back to `u` that the new edge would close.

## Contract guarantees

`verify_rank` checks the supplied rank in O(E) time. Returning `sources.len` establishes `valid_rank(sources, targets, rank)`. A smaller result identifies the first edge with an endpoint outside the rank array or a source rank greater than or equal to its target rank. A valid rank always passes the full check.

Once a caller has verified the current graph's rank, a successful `check_edge_fast(rank, u, v)` certifies the new edge in O(1) time. If the check fails, a different ordering may still work.

`verify_path` checks in O(steps) that a vertex sequence `path[0..steps + 1]` follows valid edges indexed by `step_edges[0..steps]`, establishing `valid_path(sources, targets, path, steps)` when the return value equals `steps`. `verify_path_ranks` and `fill_path_ranks` associate each path vertex with its rank.

`rank_excludes_cycle` proves by induction on path length (`strictly_increasing_chain`) that no nonempty directed path in a validly ranked graph can start and end at the same vertex. `rank_excludes_return_path` proves that when `valid_rank(sources, targets, rank)` and `rank[u] < rank[v]` hold, no directed path in the graph can reach `u` from `v`, certifying that adding `(u, v)` cannot form a cycle.

## Finding and checking a witness

Both searches use a caller-provided scratch buffer of at least `3 * node_count` words.

1. **To accept an edge**, call `compute_topological_rank` for the graph plus `(u, v)`. On success, use `work[0..node_count]` as the candidate rank. Check the existing edges with `verify_rank` and the candidate edge with `check_edge_fast`. Both checks must pass.
2. **To reject an edge**, call `find_cycle_path`. For `Some(steps)`, check `verify_path(sources, targets, &work[0..node_count], &work[node_count..2 * node_count], steps) == steps`, `work[0] == v`, and `work[steps] == u`. Together these establish `is_edge_cycle_witness`. A self-loop returns `Some(0)` with `work[0] == u`. A search that produces no witness returns `None` and leaves the decision open.

In the inline provider, Kahn's algorithm and breadth-first search scan the edge list for each vertex they expand. With V vertices and E edges, their worst-case time is O(V + V·E), including scratch initialization. On a chain, generating a witness can take quadratic time. Checking a supplied rank takes one pass over the edges, and checking a supplied path takes one pass over its steps.

[Contract](dag.truss) · [Inline provider](inline/inline_dag.truss) · [Would-cycle fixture](tests/would-cycle/main.truss) · [Unverified-rank rejection](tests/would-cycle/unverified-rank/main.truss)
