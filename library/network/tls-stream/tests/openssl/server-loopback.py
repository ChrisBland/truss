"""Qualify the Truss TLS listener with a separate OpenSSL peer."""
from pathlib import Path
import subprocess
import sys


def run_case(binary, peer, fixtures, endpoint, case):
    label, identity, root, alpn, peer_state, server_exit = case
    argv = [binary, fixtures / "server.pem", fixtures / "server.key", endpoint]
    with subprocess.Popen(argv, env={}, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as server:
        try:
            port = server.stdout.readline().strip()
            assert port.isdecimal() and 0 < int(port) <= 65535, (label, port)
            command = [peer, port, identity, fixtures / root, alpn, peer_state, endpoint]
            result = subprocess.run(command, env={}, capture_output=True, timeout=8)
            assert result.returncode == 0, (label, result)
            _, stderr = server.communicate(timeout=6)
            assert server.returncode == server_exit, (label, server.returncode, stderr)
        finally:
            if server.poll() is None:
                server.terminate()
    print(f"{Path(binary).name} on {endpoint}: {label}", flush=True)


def main(fixtures, peer, binaries):
    cases = [
        ("TLS 1.3 fragmented HTTP request, exact response, and clean close",
         "fixture.local", "trusted.pem", "1", "2", 0),
        ("rejected wrong trust root", "fixture.local", "wrong.pem", "1", "5", 7),
        ("rejected wrong DNS identity", "wrong.local", "trusted.pem", "1", "4", 7),
        ("rejected TLS 1.2-only client", "fixture.local", "trusted.pem", "1", "12", 7),
        ("rejected incompatible ALPN", "fixture.local", "trusted.pem", "2", "6", 7),
    ]
    for binary in binaries:
        for endpoint in ("127.0.0.1", "::1"):
            for case in cases:
                run_case(binary, peer, fixtures, endpoint, case)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3:])
