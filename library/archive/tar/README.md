# Ustar archives

Read or write POSIX ustar archives containing regular files and directories. The reader reports checksum errors separately from malformed or unsupported headers. For local path or size overrides, use the PAX reader. [Ustar format](https://www.gnu.org/software/tar/manual/html_node/Standard.html) · [PAX reader](pax/README.md)

## Contract guarantees

An accepted header gives bounded name and prefix fields and a size within the ustar profile. Given a valid body extent, callers can prove where the member data ends and where the next header begins after block padding. The reader reports the end of the archive after two zero blocks.

Header and end-marker writes are confined to their respective output prefixes. Rejected writes preserve the entire destination. Full byte-for-byte correspondence with the ustar format remains open. [Public contract](tar.truss) · [Native and rejection cases](package.tests)
