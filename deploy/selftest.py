#!/usr/bin/env python3
"""Self-test for the Cloud Run shim, runnable without GCP.

Starts the real HTTP handler in-process against a locally built checker and
replays the three release fixtures. If this passes, the only thing left for B is
the container image — the routing and exit-code mapping are already known good.

    python deploy/selftest.py                       # uses .lake/build/bin/certcore[.exe]
    CERTCORE_BIN=/usr/local/bin/certcore python deploy/selftest.py
"""

from __future__ import annotations

import json
import os
import pathlib
import sys
import threading
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer

ROOT = pathlib.Path(__file__).resolve().parent.parent


def default_binary() -> str:
    exe = ".exe" if os.name == "nt" else ""
    return str(ROOT / ".lake" / "build" / "bin" / f"certcore{exe}")


def post(port: int, program: str, certificate: str) -> tuple[int, dict]:
    body = json.dumps({"program": program, "certificate": certificate}).encode("utf-8")
    req = urllib.request.Request(
        f"http://127.0.0.1:{port}/check",
        data=body,
        headers={"content-type": "application/json"},
    )
    try:
        with urllib.request.urlopen(req) as resp:
            return resp.status, json.loads(resp.read())
    except urllib.error.HTTPError as err:
        return err.code, json.loads(err.read())


def main() -> int:
    binary = os.environ.get("CERTCORE_BIN") or default_binary()
    if not pathlib.Path(binary).exists():
        print(f"FAILED: no checker at {binary}; run `lake build` or set CERTCORE_BIN")
        return 2
    os.environ["CERTCORE_BIN"] = binary
    os.environ.setdefault("CHECKER_DIGEST", "sha256:selftest")
    # The checker needs somewhere to write two temp files; keep that inside the
    # checkout so a sandboxed (or read-only-temp) environment can still run this.
    scratch = ROOT / "scratch" / "shim-selftest"
    scratch.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("CERTCORE_TMP", str(scratch))

    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import shim  # noqa: E402  (needs the environment above)

    server = ThreadingHTTPServer(("127.0.0.1", 0), shim.Handler)
    port = server.server_address[1]
    threading.Thread(target=server.serve_forever, daemon=True).start()

    program = (ROOT / "examples" / "golden.imp").read_text(encoding="utf-8")
    cases = [
        ("golden.cert.json", 200, "accept"),
        ("golden-bad-edge.cert.json", 422, "reject"),
        ("golden-bad-hash.cert.json", 400, "malformed"),
    ]

    failures = 0
    try:
        with urllib.request.urlopen(f"http://127.0.0.1:{port}/health") as resp:
            print(f"health     {resp.status} {resp.read().decode()}")
        for name, want_code, want_verdict in cases:
            cert = (ROOT / "examples" / name).read_text(encoding="utf-8")
            code, body = post(port, program, cert)
            ok = code == want_code and body.get("verdict") == want_verdict
            failures += 0 if ok else 1
            print(f"{name:28s} {code} {body.get('verdict'):9s} {body.get('check_ms')} ms "
                  f"{body.get('diagnostic', '')[:70]}")
            if not ok:
                print(f"  FAILED: wanted {want_code}/{want_verdict}")
    finally:
        server.shutdown()

    if failures:
        print(f"FAILED: {failures} case(s)")
        return 1
    print("ok: shim maps the CLI's exit codes correctly on all three fixtures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
