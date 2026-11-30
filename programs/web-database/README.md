# Web database acceptance app

`web-database` runs the application handler against the scripted SQL provider and a finite HTTP/1.x transcript. Stdin supplies consecutive fixed-length requests from separate scripted exchanges. Stdout contains their responses in order. All exchanges share one in-memory database session. Each response uses `Connection: close`.

- `GET /` renders the current counter through the HTML fragment template. `GET /counter` serves `{"value":N}` as JSON. `HEAD` returns the corresponding response metadata.
- `POST /counter` accepts JSON by default or with `application/json`. The object has one literal field named `"value"` and a decimal integer from 0 through 9,223,372,036,854,775,807. JSON whitespace is accepted and `-0` is read as zero. The response uses the canonical decimal spelling. [Typed JSON fields](../../library/encoding/json-codec/README.md)
- With `multipart/form-data`, the app accepts one decimal text field named `value` with one Content-Disposition field and a closing boundary. It admits quoted boundary values. Ambiguous headers or boundaries, extra parts, unrelated fields, and trailing bytes produce a 400 response before SQL runs. [Multipart form-data](https://www.rfc-editor.org/rfc/rfc7578.html#section-4)
- Each request head is limited to 4,096 bytes, each JSON body to 128 bytes, and each multipart entity to 512 bytes. The transcript is limited to 16,384 bytes. The runner stops after a framing or database failure. An uncertain database outcome returns 503 and consumes the session without retrying. If writing a response fails after a commit, the commit can already have taken effect.

Build the standalone package, run a transcript, and check the native suite in the [web database capstone](../../docs/language/17-http-service.md#run-the-scripted-example).

The source checks bound each request and response span against its supplied buffer and check ownership of the database session. An update returns a reusable database owner only after the provider confirms commit and the owner is idle in autocommit mode. The native fixture checks the rendered HTML, JSON and form updates, rejection without a database change, integer and body limits, and retirement after an uncertain commit. The replay uses the same application sources and pinned providers. [Native fixture](tests/session/main.truss)

The handler binds the parsed integer separately from the constant SQL text. The companion [live acceptance app](live/README.md) uses the same media selection, parsing, routing, and response code with TLS 1.3 and PostgreSQL.
