#ifndef TRUSS_TLS13_LINUX_SOCKET_H
#define TRUSS_TLS13_LINUX_SOCKET_H

#include <openssl/ssl.h>

// Attaches a borrowed nonblocking socket. The transport retains ownership.
int tls13_linux_attach_socket(SSL *session, int fd);

#endif
