# HPACK static header table

Expand one of HPACK's 61 fixed header-field entries into a name and value in caller-owned storage. A static field can have an empty value. [HPACK static table](https://www.rfc-editor.org/rfc/rfc7541.html#appendix-A)

## Contract guarantees

A successful lookup identifies a nonempty name followed by a bounded value. An invalid index or insufficient space leaves the entire destination unchanged. Native cases compare every entry against an independent table. [Contract](hpack_static_table.truss) · [Package cases](package.tests)
