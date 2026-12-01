#!/usr/bin/env python3
"""M12.3: three-minute CertCore demo (after the README build steps).

Shows: forced analyzer certificate -> accepted check -> mutated bound ->
concrete rejection -> audit line -> frontier summary.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRATCH = ROOT / "scratch" / "demo"
GOLDEN_IMP = ROOT / "examples" / "golden.imp"


def run(cmd: list[str], expect: int | None = None) -> subprocess.CompletedProcess:
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True)
    if expect is not None and proc.returncode != expect:
        print(f"FAILED: {' '.join(cmd)} exited {proc.returncode}")
        print(proc.stdout.decode(errors="replace"))
        print(proc.stderr.decode(errors="replace"))
        raise SystemExit(1)
    return proc


def analyzer_base() -> list[str]:
    override = os.environ.get("CERTCORE_ANALYZE", "")
    if override:
        return override.split()
    return ["cabal", "--project-dir=haskell", "run", "certcore-analyze", "--offline", "--"]


def main() -> int:
    SCRATCH.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()

    print("== 1. analyzer: golden.imp -> certificate ==")
    ast = SCRATCH / "golden.ast.json"
    proc = run(["lake", "exe", "certcore", "ast", str(GOLDEN_IMP)], expect=0)
    ast.write_bytes(proc.stdout)
    cert = SCRATCH / "golden.cert.json"
    run(analyzer_base() + ["--depth", "0", str(ast), str(cert)], expect=0)
    print(f"certificate: {cert.stat().st_size} bytes")

    print("\n== 2. checker: accepted certificate ==")
    proc = run(["lake", "exe", "certcore", "check", str(GOLDEN_IMP), str(cert)], expect=0)
    print(proc.stdout.decode(errors="replace").strip())

    print("\n== 3. mutate one certified bound (x at point 1: 4 -> 5) ==")
    data = json.loads(cert.read_text(encoding="utf-8"))
    changed = False
    for state in data["states"]:
        if state["point"] == 1:
            state["state"]["vars"]["x"] = {"lo": 5, "hi": 5}
            changed = True
            break
    if not changed:
        print("FAILED: point 1 state not found")
        return 1
    bad = SCRATCH / "golden-bad.cert.json"
    bad.write_text(json.dumps(data, separators=(",", ":")), encoding="utf-8")
    proc = run(["lake", "exe", "certcore", "check", str(GOLDEN_IMP), str(bad)], expect=1)
    diagnostic = (proc.stdout or proc.stderr).decode(errors="replace").strip()
    print(diagnostic)
    if "reject:" not in diagnostic:
        print("FAILED: mutation was not rejected with a diagnostic")
        return 1

    print("\n== 4. audit: the theorem behind step 2 ==")
    proc = run(["lake", "env", "lean", "lean/CertCore/Audit.lean"], expect=0)
    text = (proc.stdout + proc.stderr).decode(errors="replace")
    line = next(
        (ln for ln in text.splitlines() if "CertCore.check_sound" in ln),
        "",
    )
    print(line or "FAILED: check_sound line not found in audit")
    if "check_sound" not in line:
        return 1

    print("\n== 5. frontier: 31/90 configurations accepted; 12 unique programs ==")
    summary = ROOT / "bench" / "results" / "frontier_summary.csv"
    if summary.exists():
        print(summary.read_text(encoding="utf-8").strip())
    else:
        print("(run python bench/plot_frontier.py to regenerate the summary)")

    elapsed = time.perf_counter() - t0
    print(f"\ndemo wall time: {elapsed:.2f}s")
    if elapsed > 180:
        print("FAILED: demo exceeded 3 minutes")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
