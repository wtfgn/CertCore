#!/usr/bin/env python3
"""Cloud Run front door for the CertCore trusted checker (play B).

Design rule: this process decides nothing. It writes two temporary files, runs
the certified CLI, and maps that CLI's exit codes to HTTP. Any verdict logic
added here would move the TCB out of Lean and invalidate `check_sound`'s
subject, so there is none.

    POST /check  {"program": "<.imp source>", "certificate": "<cert json>"}
        200  accept
        422  reject     (semantic: the certificate does not prove safety)
        400  malformed  (bad program, bad certificate, hash mismatch)
    GET  /health    liveness + which checker build this instance runs

Every request prints one JSON line to stdout; Cloud Logging collects it and a
sink can route it to BigQuery (see deploy/README.md).
"""

from __future__ import annotations

import json
import os
import subprocess
import tempfile
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BIN = os.environ.get("CERTCORE_BIN", "/usr/local/bin/certcore")
DIGEST = os.environ.get("CHECKER_DIGEST", "unknown")
MAX_BODY = int(os.environ.get("MAX_BODY_BYTES", str(1 << 20)))  # 1 MiB
TIMEOUT = float(os.environ.get("CHECK_TIMEOUT_S", "10"))
# Writable scratch space for the two temp files. Unset means the system temp
# dir, which is what Cloud Run provides at /tmp (in-memory). Operators can point
# it at a tmpfs or a writable volume.
SCRATCH_DIR = os.environ.get("CERTCORE_TMP") or None

# certcore CLI contract: 0 accept, 1 semantic reject, 2 malformed.
STATUS = {0: ("accept", 200), 1: ("reject", 422), 2: ("malformed", 400)}


def write_temp(suffix: str, text: str) -> str:
    """Write one input file and return its path.

    Uses mkstemp rather than a temp directory: one file per input, no per-request
    directory churn, and unique names keep concurrent requests independent.
    """
    fd, path = tempfile.mkstemp(dir=SCRATCH_DIR, suffix=suffix, prefix="certcore-")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(text)
    return path


def run_check(program: str, certificate: str) -> tuple[dict, int, float]:
    """Run the checker exactly once. Returns (payload, http_status, elapsed_ms)."""
    prog = ""
    cert = ""
    try:
        prog = write_temp(".imp", program)
        cert = write_temp(".json", certificate)

        started = time.perf_counter()
        try:
            proc = subprocess.run(
                [BIN, "check", prog, cert],
                capture_output=True,
                text=True,
                errors="replace",
                timeout=TIMEOUT,
            )
        except subprocess.TimeoutExpired:
            elapsed = round((time.perf_counter() - started) * 1000.0, 1)
            return (
                {"verdict": "timeout", "diagnostic": f"checker exceeded {TIMEOUT}s"},
                504,
                elapsed,
            )
        elapsed = round((time.perf_counter() - started) * 1000.0, 1)

        verdict, http_status = STATUS.get(proc.returncode, ("malformed", 400))
        lines = (proc.stdout or proc.stderr or "").strip().splitlines()
        diagnostic = lines[0] if lines else ""
        return {"verdict": verdict, "diagnostic": diagnostic}, http_status, elapsed
    finally:
        for path in (prog, cert):
            if path:
                try:
                    os.unlink(path)
                except OSError:
                    pass


class Handler(BaseHTTPRequestHandler):
    server_version = "certcore/1"
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt: str, *args) -> None:  # keep stdout for JSON only
        pass

    def _send(self, http_status: int, body: dict) -> None:
        raw = json.dumps(body).encode("utf-8")
        self.send_response(http_status)
        self.send_header("content-type", "application/json")
        self.send_header("content-length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)

    def do_GET(self) -> None:  # noqa: N802
        if self.path in ("/", "/health"):
            self._send(200, {"ok": True, "checker": DIGEST})
        else:
            self._send(404, {"error": "not found"})

    def do_POST(self) -> None:  # noqa: N802
        if self.path != "/check":
            self._send(404, {"error": "not found"})
            return

        try:
            length = int(self.headers.get("content-length") or 0)
        except ValueError:
            self._send(400, {"error": "bad content-length"})
            return
        if length <= 0:
            self._send(411, {"error": "length required"})
            return
        if length > MAX_BODY:
            self._send(413, {"error": f"body must be at most {MAX_BODY} bytes"})
            return

        try:
            payload = json.loads(self.rfile.read(length))
        except Exception:
            self._send(400, {"error": "body is not JSON"})
            return
        if not isinstance(payload, dict):
            self._send(400, {"error": "body must be a JSON object"})
            return

        program = payload.get("program")
        certificate = payload.get("certificate")
        if not isinstance(program, str) or not isinstance(certificate, str):
            self._send(400, {"error": "program and certificate must be strings"})
            return

        result, http_status, elapsed = run_check(program, certificate)
        result.update({"checker": DIGEST, "check_ms": elapsed})
        print(
            json.dumps(
                {
                    "severity": "INFO",
                    "message": "certcore.check",
                    "verdict": result["verdict"],
                    "diagnostic": result.get("diagnostic", ""),
                    "check_ms": elapsed,
                    "checker": DIGEST,
                    "program_bytes": len(program),
                    "certificate_bytes": len(certificate),
                }
            ),
            flush=True,
        )
        self._send(http_status, result)


def main() -> None:
    port = int(os.environ.get("PORT", "8080"))
    server = ThreadingHTTPServer(("", port), Handler)
    print(json.dumps({"message": "listening", "port": port, "checker": DIGEST}), flush=True)
    server.serve_forever()


if __name__ == "__main__":
    main()
