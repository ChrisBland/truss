# Relative path components

Split a counted path into names that can be opened one at a time relative to a directory handle. The input is opaque host name bytes. Decode URL paths before validating their components.

## Contract guarantees

An admitted name is nonempty, fits the caller’s limit, and contains neither slash nor NUL. The special names `.` and `..` are rejected. A directory result identifies the slash and advances to the next component. A leaf spans the supplied remainder, so an empty component or trailing slash cannot pass as a name.

Use the rooted directory provider for resolution and symlink policy. [Contract](relative_path.truss) · [Rooted directories](../README.md) · [Tests](package.tests)
