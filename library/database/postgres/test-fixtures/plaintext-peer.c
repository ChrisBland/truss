#define _POSIX_C_SOURCE 200809L
#include <arpa/inet.h>
#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

static int read_exact(int fd, uint8_t *output, size_t length) {
    while (length != 0) {
        ssize_t count = recv(fd, output, length, 0);
        if (count <= 0) {
            if (count < 0 && errno == EINTR) continue;
            return 0;
        }
        output += count;
        length -= (size_t)count;
    }
    return 1;
}

static int skip(size_t *offset, size_t size, size_t length) {
    if (size > length - *offset) return 0;
    *offset += size;
    return 1;
}

static size_t u16(const uint8_t *bytes) {
    return (size_t)bytes[0] * 256 + bytes[1];
}

static int postgres_alpn(const uint8_t *hello, size_t length) {
    static const uint8_t postgres[] = {0, 11, 10, 'p', 'o', 's', 't', 'g', 'r', 'e', 's', 'q', 'l'};
    size_t offset = 38;
    if (length < offset + 1 || hello[0] != 1 ||
        (size_t)hello[1] * 65536 + u16(hello + 2) != length - 4) return 0;
    size_t session = hello[offset++];
    if (!skip(&offset, session, length) || length - offset < 2) return 0;
    size_t ciphers = u16(hello + offset);
    if (!skip(&offset, ciphers + 2, length) || length - offset < 1) return 0;
    size_t compression = hello[offset++];
    if (!skip(&offset, compression, length) || length - offset < 2) return 0;
    size_t extensions = u16(hello + offset);
    offset += 2;
    if (extensions != length - offset) return 0;
    int seen = 0;
    while (length - offset >= 4) {
        size_t type = u16(hello + offset);
        size_t size = u16(hello + offset + 2);
        offset += 4;
        if (size > length - offset) return 0;
        if (type == 16) {
            if (seen || size != sizeof postgres || memcmp(hello + offset, postgres, size) != 0) return 0;
            seen = 1;
        }
        offset += size;
    }
    return seen && offset == length;
}

static int probe(int peer) {
    struct timeval timeout = {.tv_sec = 5, .tv_usec = 0};
    if (setsockopt(peer, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof timeout) != 0 ||
        setsockopt(peer, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof timeout) != 0) return 0;
    uint8_t header[5], hello[16384];
    if (!read_exact(peer, header, sizeof header) || header[0] != 0x16 || header[1] != 3) return 0;
    size_t length = u16(header + 3);
    if (length > sizeof hello || !read_exact(peer, hello, length) || !postgres_alpn(hello, length)) return 0;
    // PostgreSQL's plaintext refusal must never trigger a plaintext startup.
    if (send(peer, "N", 1, 0) != 1 || shutdown(peer, SHUT_WR) != 0) return 0;
    ssize_t count = recv(peer, header, 1, 0);
    if (count == 0) return 1;
    if (count != 1 || header[0] != 0x15 || !read_exact(peer, header + 1, 4) || header[1] != 3) return 0;
    size_t alert = u16(header + 3);
    return alert > 0 && alert <= sizeof hello && read_exact(peer, hello, alert) && recv(peer, header, 1, 0) == 0;
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--ephemeral") != 0)) return 2;
    signal(SIGPIPE, SIG_IGN);
    int server = socket(AF_INET, SOCK_STREAM, 0);
    if (server < 0) return 1;
    int reuse = 1;
    struct sockaddr_in endpoint = {.sin_family = AF_INET, .sin_port = htons(argc == 2 ? 0 : 6432)};
#ifdef __APPLE__
    endpoint.sin_len = sizeof endpoint;
#endif
    if (inet_pton(AF_INET, "127.0.0.1", &endpoint.sin_addr) != 1 ||
        setsockopt(server, SOL_SOCKET, SO_REUSEADDR, &reuse, sizeof reuse) != 0 ||
        bind(server, (struct sockaddr *)&endpoint, sizeof endpoint) != 0 || listen(server, 1) != 0) {
        perror("plaintext peer setup");
        close(server);
        return 1;
    }
    socklen_t endpoint_length = sizeof endpoint;
    if (getsockname(server, (struct sockaddr *)&endpoint, &endpoint_length) != 0) {
        perror("plaintext peer address");
        close(server);
        return 1;
    }
    printf("ready %u\n", (unsigned int)ntohs(endpoint.sin_port));
    fflush(stdout);
    struct pollfd ready = {.fd = server, .events = POLLIN, .revents = 0};
    int peer = poll(&ready, 1, 15000) == 1 ? accept(server, NULL, NULL) : -1;
    int ok = peer >= 0 && probe(peer);
    if (peer >= 0) close(peer);
    if (ok) ok = poll(&ready, 1, 500) == 0;
    close(server);
    if (!ok) {
        fputs("unexpected PostgreSQL ClientHello or plaintext retry\n", stderr);
        return 1;
    }
    puts("direct ClientHello with postgresql ALPN and no plaintext fallback");
    return 0;
}
