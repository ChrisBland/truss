# Truss HTTP client

This command fetches a single response from an IPv4 or IPv6 peer using the Truss standard library. `get` sends the decoded response body to stdout. `head` sends the final response head to stdout. A numeric address or hostname selects the peer. The separate Host argument lets the HTTP service choose a virtual host. The Darwin providers run on arm64 macOS.

## Build and run

```sh
cargo build --locked --offline --release --manifest-path bootstrap/Cargo.toml
bootstrap="$PWD/bootstrap/target/release/truss"
work=$(mktemp -d)
TRUSS_LIBRARY_ROOT="$PWD" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin compiler
truss="$work/truss-compiler"
"$bootstrap" build compiler -o "$truss"
adapter=/path/to/approved/libtruss-tls-engine.dylib
mkdir "$work/app" "$work/prebuilt"
cp programs/http-client/*.truss programs/http-client/package.lock "$work/app/"
TRUSS_LIBRARY_ROOT="$PWD" "$bootstrap" fetch --offline --locked --target aarch64-apple-darwin "$work/app"
cp "$adapter" "$work/prebuilt/libtruss-tls-engine.dylib"
package_hash=$(shasum -a 256 "$work/app/package.lock" | cut -d ' ' -f 1)
adapter_hash=$(shasum -a 256 "$adapter" | cut -d ' ' -f 1)
printf 'truss-native-tls-engine-lock-v1\ntarget aarch64-apple-darwin\nbackend rustls\npackage-lock %s\nlibtruss-tls-engine.dylib %s\n' \
    "$package_hash" "$adapter_hash" > "$work/prebuilt/package.native.lock"
"$bootstrap" stage-native --rustls "$work/app" "$work/prebuilt" "$work/bundle"
"$bootstrap" build-native --compiler "$truss" "$work/app" "$work/bundle" http-client
"$bootstrap" verify-native --bound --package "$work/app" "$work/bundle" http-client
client="$work/bundle/http-client"
"$client" get 127.0.0.1 8080 /health 127.0.0.1:8080
"$client" head 127.0.0.1 8080 /health 127.0.0.1:8080 2000
"$client" get ::1 8080 /health '[::1]:8080'
"$client" get localhost 8080 /health localhost:8080
"$client" --tls --ca-file ./local-root.pem get localhost 8443 /health service.example
```

The final positional argument sets the timeout in milliseconds and defaults to 10,000. The application starts its request and response deadline before connecting. The TLS provider applies the same duration to its connection cutoff. The stdout destination can apply its own backpressure. Plain HTTP is the default. The target is an encoded origin path and optional query. Plain HTTP accepts a bare IPv6 peer address with an optional numeric scope such as `fe80::1%4`. In the separate HTTP Host argument, enclose an IPv6 literal in brackets, followed by the optional port. The client uses `HttpTransport.write_closing_request` to write the complete request head, including `Connection: close`. [Numeric IP addresses](../../library/network/ip-address/README.md) · [Request serialization](../../library/network/http-transport/README.md)

For plain HTTP, hostname resolution precedes the exchange deadline and follows Darwin resolver policy. The client asks for the first address in each family, tries IPv4 first, and falls back to IPv6 when IPv4 is unavailable or its connection fails before any request bytes are sent. A connection timeout ends the exchange. Names can contain up to 253 ASCII letters, digits, dots, and hyphens. Invalid dotted numeric addresses are rejected as arguments. [Darwin DNS](../../library/network/dns/README.md)

`--tls` uses the Truss TCP provider with the isolated Rustls engine. Pass `--ca-file PATH` after `--tls` to select a PEM CA bundle of up to 64 KiB. The macOS trust policy applies when the flag is absent. The peer argument supplies the certificate reference identity, while the Host argument supplies the HTTP authority. The client classifies the original peer as a DNS name, an IPv4 address, or a bare unscoped IPv6 address before connecting. TLS hostname resolution and the handshake share a deadline, which the Truss provider checks after each synchronous resolver call. [Reference identity cases](tests/reference-identity/main.truss) · [Authenticated TLS streams](../../library/network/tls/README.md) · [Native adapter qualification](../../library/network/tls-stream/engine/backend/README.md#build-the-macos-adapter)

The application streams bodies through a reusable 4 KiB read buffer. Its policy limits one response head to 16 KiB, one chunk metadata line to 1 KiB, total chunk metadata to 1 MiB, decoded body bytes to 64 MiB, and informational responses to eight. Library callers supply their own limits. [HTTP client framing](../../library/network/http-client/README.md) · [Buffered I/O](../../library/io/buffered-bytes/README.md)

Truss checks that the head and body loops preserve the bounds of the unread window. On a successful write the driver advances its start by the exact number of bytes the decoder consumed. A failed write leaves both endpoints unchanged and reports how much of the selected payload the host acknowledged. The body loop can request another receive only when the window is empty and EOF has not been seen. Exact byte acceptance follows the Darwin write contract. [Driver contracts](wire.truss) · [Files contract](../../library/io/files/files.truss)

At each head-parser handoff, the checked driver calls `append_first_head` on the current unread window and advances `window.first` by the reported count. It keeps `window.last` and the exact bytes after the consumed prefix. The refill loop records the bytes actually received before buffer reuse. Every complete head returned by `read_head` ends at the first CRLFCRLF, including delimiters split across refills. The receipt proves that a capacity limit fills the head buffer, and that an incomplete terminal receive exhausts the unread window. [Shipping loop](wire.truss) · [Append contract](../../library/network/http-client/http_client.truss) · [Native split fixture](../../library/network/http-client/tests/first-head/main.truss)

The transport source check follows the head reader and body readers through refill, TCP and TLS dispatch, and the application result. A refill requires an exhausted window. A progress result proves that the window exposes exactly the positive count reported by the transport. EOF, timeout, and failure preserve both window endpoints. The general body loop proves the window stays empty after EOF and neither decoder budget can increase. The host premise is that a returning read initialized the prefix it reported, and that a returning write acknowledges the exact prefix it accepted. [Transport proof check](tests/check-transport.py)

The head assembly fixture calls `append_response_head` for any finite schedule of adjacent offers in one initialized input. It carries the partial match, proves that the assembled bytes equal the consumed input prefix, and preserves the exact unread input suffix. The native cases cover empty offers, oversized widths, a delimiter across offers, and an incomplete head. [Head assembly fixture](tests/head-assembly/main.truss)

The shipping fixed-length and close-delimited paths share a receive and output loop. Its receipt records the exact received bytes, acknowledged output, and committed wire offset. A valid fixed-length read completes at the declared length or reports truncation on early EOF. A close-delimited read completes at clean EOF, including when its body exactly meets the budget, and leaves the first excess byte unread. On a short write either mode leaves the current offer uncommitted. [Shipping contiguous-body loop](fixed.truss) · [Provider proof check](../../library/network/http-client/tests/fixed/check.py)

The contiguous-body composition proof takes two receipts admitted against the same immutable wire, with full writes and clean EOF if either reader reaches the end. For either mode it derives the same terminal result, acknowledged bytes, and first unread offset even when the two readers prefetch different amounts. The scripted native cases also exercise timeout and receive failure. [Receipt composition](tests/fixed-response/contiguous-composition.truss) · [Scripted close-delimited proof](tests/fixed-response/close-delivery.truss)

The chunked loop captures the incoming unread prefix and appends each successful refill to that erased history before it can reuse the buffer. It separately captures each accepted stdout prefix and returns the wire history followed by the cumulative acknowledged output. Its exit contract relates the exact retained unread bytes to the captured transcript at the committed wire offset. A short write leaves the current offer physically unread and reports the logical wire offset after its accepted prefix. These checks assume the returning TCP or TLS read initializes its reported prefix and the returning write accepts its reported prefix. The live decoder keeps every incomplete metadata line equal to the suffix of the captured wire at the committed offset. It checks the first CRLF directly on that wire and passes the exact line to the pinned size or trailer parser. An empty offer preserves the retained line. [Shipping chunked loop](chunk.truss) · [Terminal cases](tests/fixed-response/chunk-delivery.truss)

The shipping dispatcher exposes the first metadata CRLF in its captured transcript when a line completes. When the portion up to the nearest offer, line, or framing limit has no CRLF, the dispatcher proves it consumes exactly that portion. A metadata offer charges only the framing budget. The paired proof shares the production cursor updates for metadata, data, and separators. With full writes, the live and modeled receipts account for the exact wire and output lengths through the decoded and framing budgets. The receipt composition lemma transfers modeled output and unread-byte guarantees once the shipping terminal offset and acknowledged output agree with the first modeled schedule. The remaining obligation is to derive that agreement and terminal status for the whole shipping chunk loop under exact-prefix receives, common EOF, and full writes. [Shipping dispatch contracts](chunk.truss) · [Paired metadata proof](tests/fixed-response/live-chunk-step.truss) · [Receipt composition](tests/fixed-response/composition.truss)

The paired chunked proof runs the shipping size, payload, separator, and trailer decisions on the same immutable wire. The proof follows two independent continuous receive schedules through each phase and checks the same terminal outcome and acknowledged bytes under ordered exact reads, a common EOF, timeout, or failed receive at a fixed offset, and returning writes that acknowledge an exact prefix through a common writable offset. After a short write, the logical first unacknowledged payload byte agrees. Each physical cursor still points to the start of its own failed offer, which can differ across receive schedules. A companion ranked proof drives the production decoder and publication helper through complete scripted receives and relates the physical unread bytes to the wire transcript. Native cases compare both receipts with the production-decoder driver on the same receive scripts. They exercise both cursors, prefetch, truncation, timeout, and receive failure. [Paired receive proof](tests/fixed-response/paired-chunk-body.truss) · [Complete scripted receive proof](tests/fixed-response/chunk-live-transport.truss)

The scripted driver also hands the retained chunked body suffix directly to the production head reader's `append_first_head` and discard operations. The proof checks the exact bytes copied from the completed body's wire offset and the unchanged unread remainder. Native cases cover a full following head and a following head with only its first byte prefetched. They also run the paired proof on two chunked responses and check both end offsets and their combined payload. [Following-head receipt and native cases](tests/fixed-response/chunk-next-head.truss)

A handoff lemma uses the wire portion of the captured receive and stdout receipt. Given agreement with the transcript on its published prefix and agreement on the first body's terminal offset, it proves the next head starts at the paired receipt's boundary and copies the exact bytes from that coordinate. The native case feeds a captured scripted receipt and the paired two-response proof's second-message coordinate through that lemma. [Captured handoff](tests/fixed-response/chunk-history-handoff.truss)

The continuous paired fixture retains each schedule’s independent publication and offer indices through both response heads and bodies. Both copies end each head at the first CRLFCRLF. The second head starts at the first body’s committed boundary, and the second body uses the remaining writable prefix. The fixture checks completion, a short second-body write, and a truncated second head under one immutable wire and common receive and write limits. [Continuous paired fixture](tests/fixed-response/chunk-follow-receives.truss)

The paired head proof admits the actual shipping receipt against the immutable wire and relates it to an independent receive schedule. Both pick the same first delimiter and leave the exact wire suffix at that coordinate. For GET and HEAD, the exact copied views give equal framing, protocol version, status, and length. The two-response fixture proves that a head’s unread slice becomes the initial chunk body prefix and that the first body’s unread wire becomes the initial prefix of the next head. Qualification exercises the same fixture against coalesced or fragmented loopback traffic over IPv4, IPv6 and authenticated TLS. [Live head receipt](wire.truss) · [Paired classification](tests/fixed-response/live-admitted-pair.truss) · [Two-response loopback driver](tests/fixed-response/live-two-responses.truss)

The live transport fixture checks the actual TCP or TLS bytes against successive prefixes of one immutable wire and validates the returning terminal event if the reader reaches it. It checks each real stdout acknowledgement against the same writable prefix as the model. The proof uses the production head and chunk phase operations and compares the exact acknowledged bytes, logical stop, and status with an independent receive schedule through two chunked GET responses. The two runs keep their own published extents and advance into the following head at the same logical boundary. The harness exercises complete and truncated reads and a short second-body write, and rejects a changed wire byte and a different stdout cap. [Live transport admission](tests/fixed-response/live-admitted-wire.truss) · [Live and modeled receipts](tests/fixed-response/live-admitted-pair.truss) · [Loopback cases](tests/check.py)

Accepted 204 and 304 responses and responses to HEAD take the no-body handoff. It leaves both window endpoints and the unread bytes intact. Ordinary requests make zero stdout calls on this path. A HEAD request has one output call for its selected headers and reports an output failure on a short acknowledgement. The paired fixture starts the next response at the saved offset and checks every split of representative 204, 304, and HEAD responses followed by another head in the same stream. [Shipping no-body handoff](no-body.truss) · [Paired cases](tests/fixed-response/no-body-response.truss)

The two-message fixture offers one initialized input through a shared schedule of cumulative endpoints. The body driver advances only through the current offer and exposes the next endpoint after the window is exhausted. After body completion, the next head copies bytes from the exact saved suffix, and the final unread bytes remain available. Native checks split fixed-length and chunked responses and compare the acknowledged body output and unread suffix. The stale-origin mutation preserves the window bounds and fails the exact copy clause. [Two-message fixture](tests/two-messages/main.truss)

The terminal-body fixture composes `consume_body` with `append_response_head`. After successful body completion, the next head starts at the previous unread offset plus the body parser's reported consumption. Appending that head keeps the window end fixed and preserves the exact unread suffix. The native case places a chunked terminator and the next response in a single input buffer. The exact contract rejects restoring the earlier offset even though the window bounds still hold. [Terminal-body handoff fixture](tests/body-handoff/main.truss)

The fixed-response fixture starts at a fresh GET response in an immutable wire view. It uses the published delimiter selector and parser, then proves that two arbitrary finite schedules with full acknowledgment produce the same fixed payload prefix and absolute unread offset. The writer preserves bytes beyond the copied prefix. A second proof allows a short write and distinguishes the exact accepted prefix from the uncommitted offer. Its native comparison uses the shipping window helpers and published head and body steps with a scripted receive, including short reads, timeouts, failed transfers, head and body limits, and a prefetched next response. [Fixed-response proof and native cases](tests/fixed-response/main.truss) · [Short-write proof](tests/fixed-response/delivery.truss)

The named source checks use the current application driver sources. The managed `--replay` harness replays the published TLS provider proof, builds and runs the same six deterministic Truss fixtures, and tests the live driver. It compares the two-message output exactly and exercises rejection of altered source proofs. On Darwin, managed native builds check caller proofs during the build. Their temporary candidate stage supplies no retained caller receipt for a later standalone replay. [Test suite](package.tests) · [Head and output checks](tests/check-head-assembly.py) · [Live checks](tests/check.py)

```sh
truss test programs/http-client --case head-assembly
```

```sh
truss test programs/http-client --case fixed-response --case fixed-response-replay
```

| Exit | Meaning |
| --- | --- |
| 0 | Complete response with a status below 400 |
| 2 | Invalid arguments |
| 3 | Name resolution, connection, transfer, or clock failure |
| 4 | Exchange deadline expired |
| 5 | Malformed or unsupported response |
| 6 | Response limit exceeded |
| 7 | Peer closed before the response was complete |
| 8 | The host returned an error writing stdout |
| 9 | Complete response with a status of 400 or higher |
| 10 | TLS certificate chain or peer identity verification failed |

Diagnostics go to stderr. If a response fails after a body prefix has been written, that prefix remains in stdout. With default signal handling, writing to a closed stdout pipe terminates the process with `SIGPIPE`. Check the process status before using the output.

## Test

```sh
python3 -B programs/http-client/tests/check.py --compiler "$truss" --bootstrap "$bootstrap" --adapter "$adapter" --replay
```

The loopback suite checks exact request bytes, streamed binary bodies, informational responses, early EOF, rejection, and deadlines. It exercises IPv4, IPv6, and hostname connections. The TLS cases use a controlled CA root and a mismatched certificate for the requested Host authority to check that the peer identity remains independently verified. The independent verifier checks the linked Darwin TCP, DNS, and TLS adapters under their reported ABI and host assumptions.
