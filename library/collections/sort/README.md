# Sort and ordered search

Sort unsigned keys with their payloads, order byte strings through descriptors into an arena, or search a sorted view. These operations let callers rearrange rows while preserving the relationship between each key and its data.

## Contract guarantees

`sort_ordered_word_pairs` puts equally sized views in nondecreasing key order and preserves each key and payload pair, including duplicates. It accepts unsigned scalar payloads and flat records of up to eight integer fields. Unequal lengths leave both views unchanged. Equal keys can change relative order.

`sort_ordered_byte_keys` preserves every descriptor occurrence and its valid arena span. It orders strings by unsigned byte value, with proper prefixes first and descriptor index breaking spelling ties. A subview restricts the sort to the intended rows. The tracked range operation can also tell you where a specific descriptor ended up.

`binary_search_ordered_word` takes a view already proved ordered. A hit identifies the first matching index, relative to that view. A miss proves that the key is absent.

[Contract](sort.truss) · [Paired sort fixture](tests/ordered-pairs/main.truss) · [Byte sort fixture](tests/ordered-bytes/main.truss) · [Search fixture](tests/ordered-search/fixture.truss)
