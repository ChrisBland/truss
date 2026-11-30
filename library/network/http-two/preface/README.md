# HTTP/2 connection preface

Read the startup bytes at the beginning of an HTTP/2 connection, or write a local preface advertising default settings. A client starts with the connection magic followed by SETTINGS. A server starts directly with SETTINGS. [Connection preface](https://www.rfc-editor.org/rfc/rfc9113.html#section-3.4)

## Contract guarantees

A ready result identifies the bounded payload of the peer's opening SETTINGS, including an empty payload. It contains whole settings entries, and the returned end lets the caller resume at the next frame. An undersized destination is unchanged when writing a preface. The session applies and acknowledges the peer's settings. [Contract](http_two_preface.truss) · [Settings](../settings/README.md)
