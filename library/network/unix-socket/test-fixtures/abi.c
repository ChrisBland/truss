#define _GNU_SOURCE
#include <stddef.h>
#include <sys/socket.h>
#include <sys/un.h>

_Static_assert(AF_UNIX == 1 && SOCK_STREAM == 1, "pathname stream socket");
_Static_assert(SHUT_WR == 1, "write half-close");
_Static_assert(offsetof(struct sockaddr_un, sun_path) == 2, "pathname offset");

#if defined(__APPLE__)
_Static_assert(sizeof(struct sockaddr_un) == 106, "Darwin fixed address extent");
_Static_assert(offsetof(struct sockaddr_un, sun_len) == 0, "Darwin length byte");
_Static_assert(offsetof(struct sockaddr_un, sun_family) == 1, "Darwin family byte");
_Static_assert(MSG_NOSIGNAL == 0x80000, "Darwin no-SIGPIPE send");
#elif defined(__linux__) && (defined(__aarch64__) || defined(__x86_64__))
_Static_assert(sizeof(struct sockaddr_un) == 110, "Linux address extent");
_Static_assert(offsetof(struct sockaddr_un, sun_family) == 0, "Linux family word");
_Static_assert(sizeof(((struct sockaddr_un *)0)->sun_path) >= 104, "portable path capacity");
_Static_assert(SOCK_NONBLOCK == 0x800 && SOCK_CLOEXEC == 0x80000, "Linux descriptor flags");
_Static_assert(MSG_NOSIGNAL == 0x4000, "Linux no-SIGPIPE send");
#else
#error The pathname fixture is for ARM64 Darwin and ARM64 or amd64 Linux.
#endif
