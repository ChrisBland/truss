#include "client.h"

#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/sslerr.h>
#include <openssl/x509v3.h>

#ifdef __linux__
#include "linux-socket.h"
#define tls13_attach_socket tls13_linux_attach_socket
#else
#define tls13_attach_socket SSL_set_fd
#endif

struct tls13_session {
    SSL *session;
    const unsigned char *offer;
    unsigned int offer_length;
    Tls13State state;
    bool server;
};

static const unsigned char h2[] = {2, 'h', '2'};
static const unsigned char http_one[] = {8, 'h', 't', 't', 'p', '/', '1', '.', '1'};

static const unsigned char postgresql[] = {10, 'p', 'o', 's', 't', 'g', 'r', 'e', 's', 'q', 'l'};

static const unsigned char *protocol_offer(Tls13Alpn alpn) {
    switch (alpn) {
        case TLS13_HTTP_ONE: return http_one;
        case TLS13_HTTP_TWO: return h2;
        case TLS13_POSTGRESQL: return postgresql;
        case TLS13_NO_ALPN: return NULL;
    }
    return NULL;
}

static void set_offer(Tls13Session *session, Tls13Alpn alpn) {
    session->offer = protocol_offer(alpn);
    session->offer_length = session->offer != NULL ? 1 + session->offer[0] : 0;
}

static void configure_record_io(SSL_CTX *context) {
    SSL_CTX_set_read_ahead(context, 0);
    SSL_CTX_clear_mode(context, SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER);
}

Tls13Session *tls13_session_new(int fd, const char *name, const char *ca_file, Tls13Alpn alpn) {
    if (fd < 0 || name == NULL || *name == 0 || ca_file == NULL || *ca_file == 0)
        return NULL;
    if (alpn != TLS13_NO_ALPN && protocol_offer(alpn) == NULL)
        return NULL;

    Tls13Session *client = calloc(1, sizeof(*client));
    SSL_CTX *context = SSL_CTX_new(TLS_client_method());
    if (client == NULL || context == NULL)
        goto failed;
    if (SSL_CTX_set_min_proto_version(context, TLS1_3_VERSION) != 1 ||
        SSL_CTX_set_max_proto_version(context, TLS1_3_VERSION) != 1 ||
        SSL_CTX_load_verify_locations(context, ca_file, NULL) != 1)
        goto failed;
    SSL_CTX_set_verify(context, SSL_VERIFY_PEER, NULL);
    configure_record_io(context);

    client->session = SSL_new(context);
    if (client->session == NULL)
        goto failed;
    SSL_set_hostflags(client->session,
                      X509_CHECK_FLAG_NEVER_CHECK_SUBJECT | X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
    if (SSL_set1_host(client->session, name) != 1 ||
        SSL_set_tlsext_host_name(client->session, name) != 1 ||
        tls13_attach_socket(client->session, fd) != 1)
        goto failed;

    set_offer(client, alpn);
    if (client->offer_length != 0 &&
        SSL_set_alpn_protos(client->session, client->offer, client->offer_length) != 0)
        goto failed;

    client->state = TLS13_WAIT_WRITE;
    SSL_CTX_free(context);
    return client;

failed:
    SSL_CTX_free(context);
    tls13_session_free(client);
    return NULL;
}

static int server_select(SSL *ssl, const unsigned char **out, unsigned char *out_length,
                         const unsigned char *offered, unsigned int offered_length, void *protocol) {
    (void)ssl;
    const unsigned char *configured = protocol;
    unsigned char *selected = NULL;
    if (SSL_select_next_proto(&selected, out_length, configured, 1 + configured[0], offered, offered_length)
        != OPENSSL_NPN_NEGOTIATED)
        return SSL_TLSEXT_ERR_ALERT_FATAL;
    *out = selected;
    return SSL_TLSEXT_ERR_OK;
}

static int reject_password(char *buffer, int size, int write, void *data) {
    (void)buffer;
    (void)size;
    (void)write;
    (void)data;
    return 0;
}

SSL_CTX *tls13_server_context(const char *certificate, const char *private_key, Tls13Alpn alpn) {
    const unsigned char *configured = protocol_offer(alpn);
    if (alpn != TLS13_NO_ALPN && configured == NULL)
        return NULL;
    SSL_CTX *context = SSL_CTX_new(TLS_server_method());
    if (context == NULL)
        return NULL;
    SSL_CTX_set_default_passwd_cb(context, reject_password);
    configure_record_io(context);
    if (SSL_CTX_set_min_proto_version(context, TLS1_3_VERSION) != 1 ||
        SSL_CTX_set_max_proto_version(context, TLS1_3_VERSION) != 1 ||
        SSL_CTX_use_certificate_chain_file(context, certificate) != 1 ||
        SSL_CTX_use_PrivateKey_file(context, private_key, SSL_FILETYPE_PEM) != 1 ||
        SSL_CTX_check_private_key(context) != 1 || SSL_CTX_set_num_tickets(context, 0) != 1) {
        SSL_CTX_free(context);
        return NULL;
    }
    if (configured != NULL)
        SSL_CTX_set_alpn_select_cb(context, server_select, (void *)configured);
    return context;
}

Tls13Session *tls13_session_accept(SSL_CTX *context, int fd, Tls13Alpn alpn) {
    Tls13Session *session = calloc(1, sizeof(*session));
    if (session == NULL)
        return NULL;
    session->session = SSL_new(context);
    if (session->session == NULL || tls13_attach_socket(session->session, fd) != 1) {
        tls13_session_free(session);
        return NULL;
    }
    session->server = true;
    session->state = TLS13_WAIT_READ;
    set_offer(session, alpn);
    return session;
}

static Tls13State handshake_error(SSL *session, int error) {
    if (error == SSL_ERROR_WANT_READ)
        return TLS13_WAIT_READ;
    if (error == SSL_ERROR_WANT_WRITE)
        return TLS13_WAIT_WRITE;
    long verification = SSL_get_verify_result(session);
    if (verification == X509_V_ERR_HOSTNAME_MISMATCH)
        return TLS13_REJECTED_NAME;
    if (verification != X509_V_OK)
        return TLS13_REJECTED_TRUST;
    unsigned long code = ERR_peek_last_error();
    if (ERR_GET_LIB(code) == ERR_LIB_SSL) {
        int reason = ERR_GET_REASON(code);
        if (reason == SSL_R_TLSV1_ALERT_PROTOCOL_VERSION || reason == SSL_R_UNSUPPORTED_PROTOCOL)
            return TLS13_REJECTED_VERSION;
        if (reason == SSL_R_TLSV1_ALERT_NO_APPLICATION_PROTOCOL || reason == SSL_R_NO_APPLICATION_PROTOCOL)
            return TLS13_REJECTED_ALPN;
    }
    return TLS13_ERROR;
}

static Tls13State authenticated_state(Tls13Session *client) {
    if (SSL_version(client->session) != TLS1_3_VERSION)
        return TLS13_REJECTED_VERSION;
    if (!client->server && (SSL_get0_peer_certificate(client->session) == NULL ||
                           SSL_get_verify_result(client->session) != X509_V_OK))
        return TLS13_REJECTED_TRUST;

    const unsigned char *selected = NULL;
    unsigned int length = 0;
    SSL_get0_alpn_selected(client->session, &selected, &length);
    if (client->offer_length == 0)
        return length == 0 ? TLS13_AUTHENTICATED : TLS13_REJECTED_ALPN;
    if (length != client->offer_length - 1 ||
        memcmp(selected, client->offer + 1, length) != 0)
        return TLS13_REJECTED_ALPN;
    return TLS13_AUTHENTICATED;
}

Tls13State tls13_session_step(Tls13Session *client) {
    if (client->state != TLS13_WAIT_READ && client->state != TLS13_WAIT_WRITE)
        return client->state;
    ERR_clear_error();
    int result = client->server ? SSL_accept(client->session) : SSL_connect(client->session);
    if (result == 1) {
        client->state = authenticated_state(client);
    } else {
        int error = SSL_get_error(client->session, result);
        client->state = handshake_error(client->session, error);
    }
    return client->state;
}

static Tls13Transfer transfer_result(Tls13Session *client, int result, size_t count) {
    if (result == 1)
        return (Tls13Transfer){TLS13_AUTHENTICATED, count};
    int error = SSL_get_error(client->session, result);
    if (error == SSL_ERROR_WANT_READ)
        return (Tls13Transfer){TLS13_WAIT_READ, 0};
    if (error == SSL_ERROR_WANT_WRITE)
        return (Tls13Transfer){TLS13_WAIT_WRITE, 0};

    unsigned long code = ERR_peek_last_error();
    if (error == SSL_ERROR_ZERO_RETURN)
        client->state = TLS13_CLEAN_CLOSE;
    else if (error == SSL_ERROR_SSL && ERR_GET_LIB(code) == ERR_LIB_SSL &&
             ERR_GET_REASON(code) == SSL_R_UNEXPECTED_EOF_WHILE_READING)
        client->state = TLS13_TRUNCATED;
    else
        client->state = TLS13_ERROR;
    return (Tls13Transfer){client->state, 0};
}

Tls13Transfer tls13_session_read(Tls13Session *client, void *buffer, size_t length) {
    if (client->state != TLS13_AUTHENTICATED || length == 0)
        return (Tls13Transfer){client->state, 0};
    size_t count = 0;
    ERR_clear_error();
    int result = SSL_read_ex(client->session, buffer, length, &count);
    return transfer_result(client, result, count);
}

Tls13Transfer tls13_session_write(Tls13Session *client, const void *buffer, size_t length) {
    if (client->state != TLS13_AUTHENTICATED || length == 0)
        return (Tls13Transfer){client->state, 0};
    size_t count = 0;
    ERR_clear_error();
    int result = SSL_write_ex(client->session, buffer, length, &count);
    return transfer_result(client, result, count);
}

Tls13State tls13_session_state(const Tls13Session *client) {
    return client->state;
}

size_t tls13_session_pending(const Tls13Session *client) {
    return client->state == TLS13_AUTHENTICATED ? (size_t)SSL_pending(client->session) : 0;
}

int tls13_session_version(const Tls13Session *client) {
    return client->state == TLS13_AUTHENTICATED ? SSL_version(client->session) : 0;
}

void tls13_session_shutdown(Tls13Session *client) {
    if (client->state == TLS13_AUTHENTICATED || client->state == TLS13_CLEAN_CLOSE) {
        ERR_clear_error();
        SSL_shutdown(client->session);
    }
}

void tls13_session_free(Tls13Session *client) {
    if (client != NULL) {
        SSL_free(client->session);
        free(client);
    }
}
