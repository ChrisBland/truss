#include <netdb.h>
#include <netinet/in.h>
#include <stddef.h>
#include <sys/socket.h>

_Static_assert(AF_INET == 2 && AF_INET6 == 30 && SOCK_STREAM == 1, "resolver hints");
_Static_assert(sizeof(struct addrinfo) == 48, "resolver hints extent");
_Static_assert(offsetof(struct addrinfo, ai_family) == 4, "result family and hints");
_Static_assert(offsetof(struct addrinfo, ai_socktype) == 8, "stream hint");
_Static_assert(offsetof(struct addrinfo, ai_addrlen) == 16 && sizeof(socklen_t) == 4, "result extent");
_Static_assert(offsetof(struct addrinfo, ai_addr) == 32, "result address pointer");
_Static_assert(sizeof(struct sockaddr_in) == 16, "IPv4 extent");
_Static_assert(offsetof(struct sockaddr_in, sin_len) == 0, "IPv4 length byte");
_Static_assert(offsetof(struct sockaddr_in, sin_family) == 1, "IPv4 family byte");
_Static_assert(offsetof(struct sockaddr_in, sin_addr) == 4 && sizeof(struct in_addr) == 4, "IPv4 bytes");
_Static_assert(sizeof(struct sockaddr_in6) == 28, "IPv6 extent");
_Static_assert(offsetof(struct sockaddr_in6, sin6_len) == 0, "IPv6 length byte");
_Static_assert(offsetof(struct sockaddr_in6, sin6_family) == 1, "IPv6 family byte");
_Static_assert(offsetof(struct sockaddr_in6, sin6_addr) == 8 && sizeof(struct in6_addr) == 16, "IPv6 bytes");
_Static_assert(offsetof(struct sockaddr_in6, sin6_scope_id) == 24, "IPv6 scope index");
