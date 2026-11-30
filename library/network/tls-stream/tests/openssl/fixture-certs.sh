create_fixture_certificates() (
    openssl=$1
    work=$2
    for name in trusted wrong; do
        "$openssl" req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -noenc -days 1 \
            -subj "/CN=$name-local-root" -addext basicConstraints=critical,CA:TRUE \
            -addext keyUsage=critical,keyCertSign,cRLSign \
            -keyout "$work/$name.key" -out "$work/$name.pem" >"$work/$name.log" 2>&1
    done
    "$openssl" req -new -newkey ec -pkeyopt ec_paramgen_curve:P-256 -noenc \
        -subj /CN=fixture.local -keyout "$work/server.key" -out "$work/server.csr" >"$work/server.log" 2>&1
    cat >"$work/server.ext" <<'EXT'
basicConstraints=critical,CA:FALSE
keyUsage=critical,digitalSignature
extendedKeyUsage=serverAuth
subjectAltName=DNS:fixture.local
EXT
    "$openssl" x509 -req -days 1 -in "$work/server.csr" -CA "$work/trusted.pem" \
        -CAkey "$work/trusted.key" -CAcreateserial -extfile "$work/server.ext" -out "$work/server.pem" \
        >"$work/certificate.log" 2>&1
)
