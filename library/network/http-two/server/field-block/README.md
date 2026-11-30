# HTTP/2 server field blocks

Assemble the HEADERS and CONTINUATION payloads that form one HPACK block. Offer complete frames in connection order and retain the occupied storage until the block completes.

## Contract guarantees

Only CONTINUATION on the same stream can extend an unfinished block. The returned span contains exactly the appended fragment, preserves the older prefix and unused suffix, and carries the opening frame's END_STREAM flag. Error and unrelated-frame results preserve storage.

A legacy priority self-dependency stays recorded in the receipt while assembly continues. Decode the completed block before applying the stream error so later streams keep the right HPACK state. [Contract](server_field_block.truss) · [Live server example](../../tests/reactor/README.md)
