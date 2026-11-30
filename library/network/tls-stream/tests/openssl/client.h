#ifndef TRUSS_REFERENCE_OPENSSL_TLS13_CLIENT_H
#define TRUSS_REFERENCE_OPENSSL_TLS13_CLIENT_H

#include <stddef.h>
#include <openssl/types.h>

typedef struct tls13_session Tls13Session;

typedef enum {
    TLS13_NO_ALPN,
    TLS13_HTTP_ONE,
    TLS13_HTTP_TWO,
    TLS13_POSTGRESQL,
} Tls13Alpn;

typedef enum {
    TLS13_WAIT_READ,
    TLS13_WAIT_WRITE,
    TLS13_AUTHENTICATED,
    TLS13_REJECTED_VERSION,
    TLS13_REJECTED_NAME,
    TLS13_REJECTED_TRUST,
    TLS13_REJECTED_ALPN,
    TLS13_CLEAN_CLOSE,
    TLS13_TRUNCATED,
    TLS13_ERROR,
} Tls13State;

typedef struct {
    Tls13State state;
    size_t count;
} Tls13Transfer;

// The caller keeps the descriptor open and owns its eventual close.
Tls13Session *tls13_session_new(int fd, const char *name, const char *ca_file, Tls13Alpn alpn);
SSL_CTX *tls13_server_context(const char *certificate, const char *private_key, Tls13Alpn alpn);
Tls13Session *tls13_session_accept(SSL_CTX *context, int fd, Tls13Alpn alpn);
Tls13State tls13_session_step(Tls13Session *client);
Tls13Transfer tls13_session_read(Tls13Session *client, void *buffer, size_t length);
Tls13Transfer tls13_session_write(Tls13Session *client, const void *buffer, size_t length);
Tls13State tls13_session_state(const Tls13Session *client);
size_t tls13_session_pending(const Tls13Session *client);
int tls13_session_version(const Tls13Session *client);
void tls13_session_shutdown(Tls13Session *client);
void tls13_session_free(Tls13Session *client);

#endif
