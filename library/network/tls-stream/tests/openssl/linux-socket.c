#include "linux-socket.h"

#include <errno.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdlib.h>
#include <sys/socket.h>

typedef struct {
    int fd;
    bool eof;
} SocketBio;

static BIO_METHOD *method;
static pthread_once_t method_once = PTHREAD_ONCE_INIT;

static bool retryable(int error) {
    return error == EAGAIN || error == EWOULDBLOCK || error == EINTR;
}

static int socket_read(BIO *bio, char *output, int count) {
    BIO_clear_retry_flags(bio);
    if (output == NULL || count <= 0)
        return 0;
    SocketBio *socket = BIO_get_data(bio);
    ssize_t result = recv(socket->fd, output, (size_t)count, 0);
    if (result == 0)
        socket->eof = true;
    else if (result < 0 && retryable(errno))
        BIO_set_retry_read(bio);
    return (int)result;
}

static int socket_write(BIO *bio, const char *input, int count) {
    BIO_clear_retry_flags(bio);
    if (input == NULL || count <= 0)
        return 0;
    SocketBio *socket = BIO_get_data(bio);
    ssize_t result = send(socket->fd, input, (size_t)count, MSG_NOSIGNAL);
    if (result < 0 && retryable(errno))
        BIO_set_retry_write(bio);
    return (int)result;
}

static long socket_control(BIO *bio, int command, long argument, void *pointer) {
    (void)argument;
    SocketBio *socket = BIO_get_data(bio);
    switch (command) {
    case BIO_CTRL_FLUSH:
        return 1;
    case BIO_CTRL_EOF:
        return socket != NULL && socket->eof;
    case BIO_C_GET_FD:
        if (socket == NULL)
            return -1;
        if (pointer != NULL)
            *(int *)pointer = socket->fd;
        return socket->fd;
    default:
        return 0;
    }
}

static int socket_destroy(BIO *bio) {
    free(BIO_get_data(bio));
    BIO_set_data(bio, NULL);
    BIO_set_init(bio, 0);
    return 1;
}

static void make_socket_method(void) {
    int index = BIO_get_new_index();
    if (index < 0)
        return;
    BIO_METHOD *candidate = BIO_meth_new(index | BIO_TYPE_SOURCE_SINK, "Truss nonblocking socket");
    if (candidate == NULL)
        return;
    if (BIO_meth_set_read(candidate, socket_read) != 1 ||
        BIO_meth_set_write(candidate, socket_write) != 1 ||
        BIO_meth_set_ctrl(candidate, socket_control) != 1 ||
        BIO_meth_set_destroy(candidate, socket_destroy) != 1) {
        BIO_meth_free(candidate);
        return;
    }
    method = candidate;
}

int tls13_linux_attach_socket(SSL *session, int fd) {
    if (pthread_once(&method_once, make_socket_method) != 0 || method == NULL)
        return 0;
    BIO *bio = BIO_new(method);
    if (bio == NULL)
        return 0;
    SocketBio *socket = malloc(sizeof(*socket));
    if (socket == NULL) {
        BIO_free(bio);
        return 0;
    }
    *socket = (SocketBio){.fd = fd, .eof = false};
    BIO_set_data(bio, socket);
    BIO_set_init(bio, 1);
    if (BIO_up_ref(bio) != 1) {
        BIO_free(bio);
        return 0;
    }
    SSL_set0_rbio(session, bio);
    SSL_set0_wbio(session, bio);
    return 1;
}
