# ARM64 Linux rooted directories

Open a trusted absolute root once and resolve each child relative to a held descriptor. The Linux provider refuses last-component symlinks on open. Intermediate links in the initial root can be followed by the host. Child and file handles have their own lifetime. [Rooted directories](../../README.md)

File reads require a regular file and use a positioned offset. Exclusive creation and directory-relative rename support staging without replacing an existing name at creation. Control access to the staging entry until publication or cleanup.

The source proof checks the counted name and terminator and bounds the transfers. The linked check validates the flags, modes, and syscall arguments. The filesystem and kernel supply path resolution, file kinds, and descriptor behavior. [Provider](linux_rooted_directories.truss)
