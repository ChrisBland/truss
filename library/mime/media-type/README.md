# MIME media types

Read a complete ASCII media type and iterate through its parameters without copying the field. Parameter names can be compared without regard to ASCII case. Values preserve case, and repeated names remain in wire order so the caller can reject ambiguity where it matters, such as a multipart boundary. [HTTP media type grammar](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3.1)

## Contract guarantees

A successful parse identifies bounded type and subtype spans and respects caller-supplied input and parameter limits. Each parameter advances the cursor and exposes its name and raw value in the same bytes. Quoted spans exclude their quotes. Decoding a quoted pair yields the exact byte that followed the backslash.

[Contract](media_type.truss) · [Native and replay cases](package.tests)

```sh
truss test library/mime/media-type
```
