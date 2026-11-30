#include "loopback.h"

#include <assert.h>
#include <signal.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#include <openssl/ssl.h>

static const unsigned char h2[] = {2, 'h', '2'};
static const unsigned char http_one[] = {8, 'h', 't', 't', 'p', '/', '1', '.', '1'};

static int select_protocol(SSL *session, const unsigned char **out, unsigned char *out_len,
                           const unsigned char *offered, unsigned int offered_len, void *configured) {
    (void)session;
    const unsigned char *protocol = configured;
    unsigned char *selection = NULL;
    if (SSL_select_next_proto(&selection, out_len, protocol, 1 + protocol[0], offered, offered_len) !=
        OPENSSL_NPN_NEGOTIATED)
        return SSL_TLSEXT_ERR_NOACK;
    *out = selection;
    return SSL_TLSEXT_ERR_OK;
}

static int accept_loopback(union LoopbackAddress *address, socklen_t address_length) {
    int listener = socket(address->address.sa_family, SOCK_STREAM, 0);
    assert(listener >= 0);
    assert(bind(listener, &address->address, address_length) == 0);
    assert(listen(listener, 1) == 0);
    socklen_t length = address_length;
    assert(getsockname(listener, &address->address, &length) == 0 && length == address_length);
    unsigned short port = address->address.sa_family == AF_INET6 ? address->ipv6.sin6_port : address->ipv4.sin_port;
    printf("%u\n", (unsigned int)ntohs(port));
    fflush(stdout);
    int connection = accept(listener, NULL, NULL);
    assert(connection >= 0);
    close(listener);
    return connection;
}

static void check_transfer(SSL *session, const unsigned char *protocol) {
    assert(SSL_version(session) == TLS1_3_VERSION);
    const unsigned char *selected = NULL;
    unsigned int length = 0;
    SSL_get0_alpn_selected(session, &selected, &length);
    if (protocol == NULL)
        assert(length == 0);
    else
        assert(length == protocol[0] && memcmp(selected, protocol + 1, length) == 0);

    char request[4];
    size_t at = 0;
    while (at < sizeof(request)) {
        size_t count = 0;
        assert(SSL_read_ex(session, request + at, sizeof(request) - at, &count) == 1 && count > 0);
        at += count;
    }
    assert(memcmp(request, "ping", sizeof(request)) == 0);
    size_t sent = 0;
    assert(SSL_write_ex(session, "pong", 4, &sent) == 1 && sent == 4);
}

int main(int argc, char **argv) {
    if (argc != 7 && argc != 8)
        return 2;
    union LoopbackAddress address;
    socklen_t address_length = loopback_address(argc == 8 ? argv[7] : "127.0.0.1", 0, &address);
    if (address_length == 0)
        return 2;
    int version = strcmp(argv[3], "12") == 0 ? TLS1_2_VERSION : TLS1_3_VERSION;
    const unsigned char *protocol = strcmp(argv[4], "2") == 0 ? h2 :
                                    strcmp(argv[4], "1") == 0 ? http_one : NULL;
    bool accepted = strcmp(argv[5], "yes") == 0;
    bool truncate = strcmp(argv[6], "truncate") == 0;
    signal(SIGPIPE, SIG_IGN);
    alarm(8U);
    assert(OPENSSL_init_ssl(OPENSSL_INIT_NO_LOAD_CONFIG, NULL) == 1);
    SSL_CTX *context = SSL_CTX_new(TLS_server_method());
    assert(context != NULL);
    assert(SSL_CTX_set_min_proto_version(context, version) == 1);
    assert(SSL_CTX_set_max_proto_version(context, version) == 1);
    assert(SSL_CTX_use_certificate_chain_file(context, argv[1]) == 1);
    assert(SSL_CTX_use_PrivateKey_file(context, argv[2], SSL_FILETYPE_PEM) == 1);
    assert(SSL_CTX_check_private_key(context) == 1);
    assert(SSL_CTX_set_num_tickets(context, 0) == 1);
    if (protocol != NULL)
        SSL_CTX_set_alpn_select_cb(context, select_protocol, (void *)protocol);
    SSL *session = SSL_new(context);
    assert(session != NULL);
    SSL_CTX_free(context);

    int descriptor = accept_loopback(&address, address_length);
    assert(SSL_set_fd(session, descriptor) == 1);
    int established = SSL_accept(session);
    if (accepted) {
        assert(established == 1);
        check_transfer(session, protocol);
        if (!truncate) {
            int closed = SSL_shutdown(session);
            if (closed == 0)
                closed = SSL_shutdown(session);
            assert(closed == 1);
        }
    } else if (established == 1) {
        unsigned char byte = 0;
        size_t count = 0;
        assert(SSL_read_ex(session, &byte, 1, &count) != 1 && count == 0);
    }
    SSL_free(session);
    close(descriptor);
    return 0;
}
