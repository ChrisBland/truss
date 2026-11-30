# Static file request paths

Turn an HTTP origin-form path into counted names suitable for walking a trusted directory. The provider excludes the query, splits on literal slashes, decodes each component once, and rejects names such as `.`, `..`, and decoded separators. The application decides how to handle the root path and directory indexes.

## Contract guarantees

Path selection stops at the first literal query separator. A successful directory step advances past the first literal slash, and decoded names are bounded and proven distinct from dot and dot-dot. A rejected component leaves the destination untouched, and success preserves everything after the reported name.

The provider checks individual decoded octets. The full ordered decoding relation and a character policy over the entire output prefix remain open as public guarantees. Keep the trusted root descriptor when passing each name to the filesystem. [Contract](static_path.truss) · [Rooted filesystem](../../../io/rooted-files/README.md) · [Response planning](response/README.md)
