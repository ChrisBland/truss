#include "client.h"
#include "loopback.h"

#include <assert.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/sslerr.h>

static int connect_loopback(const union LoopbackAddress *address, socklen_t address_length) {
    int descriptor = socket(address->address.sa_family, SOCK_STREAM, 0);
    assert(descriptor >= 0);
    assert(connect(descriptor, &address->address, address_length) == 0);
    return descriptor;
}

static void reject_tls12(int descriptor) {
    SSL_CTX *context = SSL_CTX_new(TLS_client_method());
    assert(context != NULL);
    assert(SSL_CTX_set_min_proto_version(context, TLS1_2_VERSION) == 1);
    assert(SSL_CTX_set_max_proto_version(context, TLS1_2_VERSION) == 1);
    SSL *session = SSL_new(context);
    SSL_CTX_free(context);
    assert(session != NULL && SSL_set_fd(session, descriptor) == 1);
    ERR_clear_error();
    int result = SSL_connect(session);
    assert(result < 0 && SSL_get_error(session, result) == SSL_ERROR_SSL);
    assert(ERR_GET_REASON(ERR_peek_last_error()) == SSL_R_TLSV1_ALERT_PROTOCOL_VERSION);
    SSL_free(session);
}

static void exchange_http(Tls13Session *session) {
    const char first[] = "POST /echo?query=1 HTTP/1.1\r\nHost: fixture.local\r\nContent-Length: 5\r\n\r\nhe";
    const char second[] = "llo";
    Tls13Transfer part = tls13_session_write(session, first, sizeof(first) - 1);
    assert(part.state == TLS13_AUTHENTICATED && part.count == sizeof(first) - 1);
    part = tls13_session_write(session, second, sizeof(second) - 1);
    assert(part.state == TLS13_AUTHENTICATED && part.count == sizeof(second) - 1);

    const char expected[] = "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 5\r\n"
                            "Content-Type: text/plain\r\n\r\nhello";
    unsigned char output[sizeof(expected)];
    size_t length = 0;
    while (length < sizeof(expected) - 1) {
        part = tls13_session_read(session, output + length, sizeof(output) - length);
        assert(part.state == TLS13_AUTHENTICATED && part.count > 0);
        length += part.count;
    }
    assert(length == sizeof(expected) - 1 && memcmp(output, expected, length) == 0);
    unsigned char sentinel = 42;
    part = tls13_session_read(session, &sentinel, 1);
    assert(part.state == TLS13_CLEAN_CLOSE && part.count == 0 && sentinel == 42);
    tls13_session_shutdown(session);
}

int main(int argc, char **argv) {
    if (argc != 6 && argc != 7)
        return 2;
    union LoopbackAddress address;
    unsigned short port = (unsigned short)strtoul(argv[1], NULL, 10);
    socklen_t address_length = loopback_address(argc == 7 ? argv[6] : "127.0.0.1", port, &address);
    if (address_length == 0)
        return 2;
    signal(SIGPIPE, SIG_IGN);
    alarm(7U);
    assert(OPENSSL_init_ssl(OPENSSL_INIT_NO_LOAD_CONFIG, NULL) == 1);
    int descriptor = connect_loopback(&address, address_length);
    if (strcmp(argv[5], "12") == 0) {
        reject_tls12(descriptor);
        close(descriptor);
        return 0;
    }
    Tls13Session *session = tls13_session_new(descriptor, argv[2], argv[3], (Tls13Alpn)atoi(argv[4]));
    assert(session != NULL);
    Tls13State outcome = tls13_session_step(session);
    assert(outcome == (Tls13State)atoi(argv[5]));
    if (outcome == TLS13_AUTHENTICATED) {
        assert(tls13_session_version(session) == TLS1_3_VERSION);
        exchange_http(session);
    } else {
        assert(tls13_session_write(session, "GET / HTTP/1.1\r\n\r\n", 18).count == 0);
    }
    tls13_session_free(session);
    close(descriptor);
    return 0;
}
