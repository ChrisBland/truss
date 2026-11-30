# HTTP/2 server response turns

Plan the next frame for one final response after the request ends. The application provides a compressed field block that fits one HEADERS frame and a body, if any. Keep the response bytes stable until the transport sends them.

## Contract guarantees

HEADERS precedes DATA. An empty or suppressed body finishes in HEADERS without using flow credit. A DATA proposal selects the largest remaining prefix that fits the frame cap and both flow windows. It accounts exactly for the credit and sets END_STREAM at the end of the body. Apply the proposal only after the transport accepts the complete frame. [Contract](server_response.truss) · [Send state](../send/README.md) · [Live server example](../../tests/reactor/README.md)
