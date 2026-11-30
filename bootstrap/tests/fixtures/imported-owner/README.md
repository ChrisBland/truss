# Imported opaque resource fields

The holder provider stores the pinned cell provider's opaque resource in its own private representation. It constructs two holders, lends the cell field through a shared holder loan, moves the exact field to the cell provider to close it, and reads a sibling scalar field. The caller observes that closing the first holder preserves the second.

The provider receipt checks straight-line ownership transfer and field loans through already proved, package-bound operations with no preconditions. It covers construction, borrows, and cleanup. The cell provider supplies its own proof and owns its private layout. The runtime check exercises the ordinary caller entry on the host architecture. The same caller takes two disjoint exclusive loans from a record of imported owners and moves both fields while retaining a scalar sibling.

```sh
sh bootstrap/tests/fixtures/imported-owner/check.sh /path/to/truss-bootstrap /path/to/truss
```

Both stages replay and reproduce the same provider receipt with pinned offline sources. They reject a second field move, direct consumption of the enclosing resource, return without release, borrowing the moved field, inspecting the imported provider's private field, and overlapping exclusive field loans. Each rejected change must leave the receipt intact.
