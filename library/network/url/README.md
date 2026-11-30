# URL references

Split a URL reference into its scheme, authority, path, query, and fragment without changing its spelling. Parse the raw query before decoding, so a literal ampersand separates fields and an escaped ampersand stays in a field. Repeated keys stay in their original order. Scheme-specific rules, host names, and ports are interpreted by the caller.

## Contract guarantees

A valid reference gives ordered spans within the original bytes. The offsets preserve the distinction between an absent query or fragment and an empty one introduced by its delimiter. A query step advances within the input and identifies literal separators at the reported boundaries. The hexadecimal pair decoder proves the exact output byte and rejects a pair containing a non-hexadecimal digit. Form decoding also interprets a plain plus as a space. [Contract](url.truss) · [Package cases](package.tests)
