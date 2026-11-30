#ifndef TRUSS_TLS_FIXTURE_LOOPBACK_H
#define TRUSS_TLS_FIXTURE_LOOPBACK_H

#include <netinet/in.h>
#include <string.h>
#include <sys/socket.h>

union LoopbackAddress {
    struct sockaddr address;
    struct sockaddr_in ipv4;
    struct sockaddr_in6 ipv6;
};

static socklen_t loopback_address(const char *endpoint, unsigned short port, union LoopbackAddress *result) {
    if (strcmp(endpoint, "127.0.0.1") == 0) {
        result->ipv4 = (struct sockaddr_in){
#ifdef __APPLE__
            .sin_len = sizeof(result->ipv4),
#endif
            .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = htons(port),
        };
        return sizeof(result->ipv4);
    }
    if (strcmp(endpoint, "::1") == 0) {
        result->ipv6 = (struct sockaddr_in6){
#ifdef __APPLE__
            .sin6_len = sizeof(result->ipv6),
#endif
            .sin6_family = AF_INET6, .sin6_addr = IN6ADDR_LOOPBACK_INIT, .sin6_port = htons(port),
        };
        return sizeof(result->ipv6);
    }
    return 0;
}

#endif
