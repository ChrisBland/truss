#define _POSIX_C_SOURCE 200809L

#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

enum { FRAME_LIMIT = 65536 };

static const unsigned char pg_alpn[] = {10, 'p', 'o', 's', 't', 'g', 'r', 'e', 's', 'q', 'l'};

static void fail(const char *message) {
    fprintf(stderr, "commit acknowledgement relay: %s\n", message);
    ERR_print_errors_fp(stderr);
    exit(1);
}

static int select_postgres(SSL *ssl, const unsigned char **out, unsigned char *outlen,
                           const unsigned char *input, unsigned int input_len, void *arg) {
    unsigned char *selected;
    (void)ssl;
    (void)arg;
    if (SSL_select_next_proto(&selected, outlen, pg_alpn, sizeof(pg_alpn), input, input_len)
            != OPENSSL_NPN_NEGOTIATED) {
        return SSL_TLSEXT_ERR_ALERT_FATAL;
    }
    *out = selected;
    return SSL_TLSEXT_ERR_OK;
}

static SSL_CTX *context(const SSL_METHOD *method) {
    SSL_CTX *ctx = SSL_CTX_new(method);
    if (ctx == NULL || SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION) != 1 ||
        SSL_CTX_set_max_proto_version(ctx, TLS1_3_VERSION) != 1) {
        fail("TLS 1.3 context");
    }
    return ctx;
}

static SSL *channel(SSL_CTX *ctx, int fd, int front) {
    SSL *ssl = SSL_new(ctx);
    if (ssl == NULL || SSL_set_fd(ssl, fd) != 1) {
        fail("TLS channel");
    }
    if (!front && (SSL_set_tlsext_host_name(ssl, "fixture.local") != 1 ||
                   SSL_set1_host(ssl, "fixture.local") != 1)) {
        fail("backend identity");
    }
    if ((front ? SSL_accept(ssl) : SSL_connect(ssl)) != 1) {
        fail("TLS handshake");
    }
    const unsigned char *selected;
    unsigned int length;
    SSL_get0_alpn_selected(ssl, &selected, &length);
    if (length != pg_alpn[0] || memcmp(selected, pg_alpn + 1, length) != 0) {
        fail("postgresql ALPN required");
    }
    return ssl;
}

static struct sockaddr_in loopback(unsigned int port) {
    struct sockaddr_in address;
    memset(&address, 0, sizeof(address));
    address.sin_family = AF_INET;
    address.sin_port = htons((uint16_t)port);
    address.sin_addr.s_addr = htonl(0x7f000001U);
    return address;
}

static int loopback_socket(void) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) {
        fail("socket");
    }
    return fd;
}

static unsigned int port_number(const char *text) {
    char *end;
    errno = 0;
    unsigned long value = strtoul(text, &end, 10);
    if (errno != 0 || end == text || *end != '\0' || value == 0 || value > 65535) {
        fail("invalid upstream port");
    }
    return (unsigned int)value;
}

static void read_exact(SSL *ssl, unsigned char *data, size_t length) {
    while (length != 0) {
        size_t count = 0;
        if (SSL_read_ex(ssl, data, length, &count) != 1 || count == 0) {
            fail("short TLS input");
        }
        data += count;
        length -= count;
    }
}

static void write_exact(SSL *ssl, const unsigned char *data, size_t length) {
    while (length != 0) {
        size_t count = 0;
        if (SSL_write_ex(ssl, data, length, &count) != 1 || count == 0) {
            fail("short TLS output");
        }
        data += count;
        length -= count;
    }
}

static size_t frame(SSL *ssl, unsigned char data[FRAME_LIMIT], int tagged) {
    size_t tag = tagged ? 1 : 0;
    read_exact(ssl, data, tag + 4);
    const unsigned char *length = data + tag;
    uint32_t count = (uint32_t)length[0] << 24 | (uint32_t)length[1] << 16 |
                     (uint32_t)length[2] << 8 | (uint32_t)length[3];
    if (count < 4 || count > FRAME_LIMIT - tag) {
        fail("invalid PostgreSQL frame extent");
    }
    read_exact(ssl, data + tag + 4, count - 4);
    return tag + count;
}

static int upstream_ready(SSL *front, SSL *back) {
    if (SSL_pending(back) > 0) {
        return 1;
    }
    if (SSL_pending(front) > 0) {
        return 0;
    }
    struct pollfd sockets[] = {
        {.fd = SSL_get_fd(back), .events = POLLIN},
        {.fd = SSL_get_fd(front), .events = POLLIN},
    };
    int ready;
    do {
        ready = poll(sockets, 2, 5000);
    } while (ready < 0 && errno == EINTR);
    if (ready <= 0) {
        fail("waiting for PostgreSQL frame");
    }
    return sockets[0].revents != 0;
}

static void await_release(SSL *front, const char *release) {
    struct pollfd client = {.fd = SSL_get_fd(front), .events = POLLIN};
    for (;;) {
        int released = access(release, F_OK) == 0;
        if (!released && errno != ENOENT) {
            fail("release marker");
        }
        int ready = poll(&client, 1, released ? 0 : 20);
        if (ready < 0 && errno == EINTR) {
            continue;
        }
        if (ready != 0 || SSL_pending(front) != 0) {
            fail("client sent or closed before release");
        }
        if (released) {
            return;
        }
    }
}

static void hold_commit(SSL *front, SSL *back, unsigned char data[FRAME_LIMIT], const char *release) {
    size_t length = frame(back, data, 1);
    if (length != 12 || data[0] != 'C' || memcmp(data + 5, "COMMIT", 7) != 0) {
        fail("expected complete backend COMMIT acknowledgement");
    }
    length = frame(back, data, 1);
    if (length != 6 || data[0] != 'Z' || data[5] != 'I') {
        fail("expected idle ReadyForQuery after COMMIT");
    }
    puts("held COMMIT acknowledgement and idle ReadyForQuery");
    fflush(stdout);
    await_release(front, release);
}

static void relay(SSL *front, SSL *back, const char *release) {
    unsigned char data[FRAME_LIMIT];
    size_t length = frame(front, data, 0);
    const unsigned char version[] = {0, 3, 0, 0};
    if (length < 8 || memcmp(data + 4, version, sizeof(version)) != 0) {
        fail("expected protocol 3.0 StartupMessage");
    }
    write_exact(back, data, length);
    for (;;) {
        int from_back = upstream_ready(front, back);
        length = frame(from_back ? back : front, data, 1);
        write_exact(from_back ? front : back, data, length);
        if (!from_back && data[0] == 'Q' && length == 12 && memcmp(data + 5, "COMMIT", 7) == 0) {
            if (release == NULL) {
                fail("unexpected COMMIT on replacement connection");
            }
            hold_commit(front, back, data, release);
            return;
        }
        if (!from_back && data[0] == 'X' && length == 5) {
            if (release != NULL) {
                fail("first connection closed without COMMIT");
            }
            return;
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 6) {
        fail("usage: commit-ack-relay POSTGRES_PORT CERT KEY TRUST RELEASE_MARKER");
    }
    signal(SIGPIPE, SIG_IGN);
    alarm(40);
    SSL_CTX *server = context(TLS_server_method());
    SSL_CTX *client = context(TLS_client_method());
    SSL_CTX_set_alpn_select_cb(server, select_postgres, NULL);
    SSL_CTX_set_verify(client, SSL_VERIFY_PEER, NULL);
    if (SSL_CTX_use_certificate_chain_file(server, argv[2]) != 1 ||
        SSL_CTX_use_PrivateKey_file(server, argv[3], SSL_FILETYPE_PEM) != 1 ||
        SSL_CTX_check_private_key(server) != 1 ||
        SSL_CTX_load_verify_locations(client, argv[4], NULL) != 1 ||
        SSL_CTX_set_alpn_protos(client, pg_alpn, sizeof(pg_alpn)) != 0) {
        fail("relay certificates or ALPN");
    }

    struct sockaddr_in local = loopback(0);
    int listener = loopback_socket();
    socklen_t extent = sizeof(local);
    if (bind(listener, (struct sockaddr *)&local, extent) != 0 || listen(listener, 2) != 0 ||
        getsockname(listener, (struct sockaddr *)&local, &extent) != 0) {
        fail("bind ephemeral loopback listener");
    }
    printf("ready %u\n", (unsigned int)ntohs(local.sin_port));
    fflush(stdout);

    struct sockaddr_in remote = loopback(port_number(argv[1]));
    for (unsigned int session = 0; session < 2; ++session) {
        int front_fd = accept(listener, NULL, NULL);
        int back_fd = loopback_socket();
        if (front_fd < 0 || connect(back_fd, (struct sockaddr *)&remote, sizeof(remote)) != 0) {
            fail("connect loopback session");
        }
        SSL *front = channel(server, front_fd, 1);
        SSL *back = channel(client, back_fd, 0);
        relay(front, back, session == 0 ? argv[5] : NULL);
        SSL_free(front);
        SSL_free(back);
        close(front_fd);
        close(back_fd);
        puts(session == 0 ? "closed original connection with COMMIT acknowledgement withheld" :
                           "forwarded replacement connection through Terminate");
        fflush(stdout);
    }
    close(listener);
    SSL_CTX_free(server);
    SSL_CTX_free(client);
    return 0;
}
