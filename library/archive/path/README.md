# Archive paths

Check a member name from a ZIP or tar archive before resolving it under an extraction directory. Names stay as counted bytes, including non-UTF-8 names. A directory entry may end in one slash.

## Contract guarantees

Every returned component is a bounded span of the original name. It contains no slash and is neither `.` nor `..`. The contract rules out absolute names, NUL, backslashes, and colons on a successful traversal step and relates the next cursor to the separator in the original bytes.

The provider validates the whole name before it returns a component. Traverse the same unchanged name with the same limits, starting at zero. A valid name is capped at 4,096 bytes, a component at 255 bytes, and depth at the caller’s budget. The public proof of an exact partition and component count remains open. Filesystem name equivalence is determined by the extraction environment. [Public contract](archive_path.truss) · [Rooted extraction](../zip/extract/README.md)
