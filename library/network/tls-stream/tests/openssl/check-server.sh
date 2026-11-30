#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    printf 'usage: sh check-server.sh OPENSSL_PEER_PREFIX BOOTSTRAP SELF_HOSTED\n' >&2
    exit 2
fi
prefix=$(CDPATH= cd -- "$1" && pwd -P)
bootstrap=$(command -v "$2")
self_hosted=$(command -v "$3")
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$fixture/../../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/truss-native-tls-fixture.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

export TRUSS_LIBRARY_ROOT="$checkout"
target=aarch64-apple-darwin
for role in live-client live-server reactor; do
    app="$work/$role"
    bundle="$work/$role-bundle"
    mkdir "$app"
    cp "$fixture/$role/"*.truss "$fixture/$role/package.lock" "$app/"
    "$bootstrap" fetch --offline --locked --target "$target" "$app"
    sh "$fixture/../../engine/backend/tests/stage-native-fixture.sh" "$bootstrap" "$target" "$app" "$bundle"
    "$bootstrap" build-native "$app" "$bundle" c0
    "$bootstrap" build-native --compiler "$self_hosted" "$app" "$bundle" c2
    for image in c0 c2; do
        "$bootstrap" verify-native --bound --package "$app" "$bundle" "$image"
    done
    "$bootstrap" verify "$app" --host --image "$bundle/c2" > "$work/$role-linked.txt"
    for symbol in open call close; do
        grep -Fq "assumption darwin.libtruss-tls-engine.truss_tls_engine_$symbol.v1" "$work/$role-linked.txt"
    done
done

"${CC:-clang}" -std=c11 -Wall -Wextra -Werror -I"$prefix/include" -L"$prefix/lib" \
    "$fixture/loopback-peer.c" -lssl -lcrypto -o "$work/loopback-peer"
"${CC:-clang}" -std=c11 -Wall -Wextra -Werror -I"$prefix/include" -L"$prefix/lib" \
    "$fixture/client.c" "$fixture/http-peer.c" -lssl -lcrypto -o "$work/http-peer"
mkdir "$work/certificates"
. "$fixture/fixture-certs.sh"
create_fixture_certificates "$prefix/bin/openssl" "$work/certificates"

python=${TRUSS_TLS_TEST_PYTHON:-python3}
"$python" -B "$fixture/live-loopback.py" "$work/certificates" "$work/loopback-peer" \
    "$work/live-client-bundle/c0" "$work/live-client-bundle/c2"
"$python" -B "$fixture/server-loopback.py" "$work/certificates" "$work/http-peer" \
    "$work/live-server-bundle/c0" "$work/live-server-bundle/c2"
for image in c0 c2; do
    "$python" -B "$fixture/reactor-loopback.py" "$work/certificates" "$work/reactor-bundle/$image"
done
