#!/usr/bin/env python3
"""M9.6: depth-0 vs depth-2 demo.

Runs examples/m96-demo at depths 0/1/2. Depth 0 must be rejected; depths 1/2
must be accepted. Writes bench/results/m96.csv.
"""

from __future__ import annotations

import csv
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRATCH = ROOT / "scratch" / "m96"
RESULTS = ROOT / "bench" / "results"
AST = ROOT / "examples" / "m96-demo.ast.json"
IMP = ROOT / "examples" / "m96-demo.imp"


def analyzer_cmd(depth: int) -> list[str]:
    override = os.environ.get("CERTCORE_ANALYZE", "")
    base = (
        override.split()
        if override
        else ["cabal", "--project-dir=haskell", "run", "certcore-analyze", "--offline", "--"]
    )
    return base + ["--depth", str(depth), str(AST)]


def run(cmd: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)


def main() -> int:
    SCRATCH.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    rows = []
    for depth in (0, 1, 2):
        cert = SCRATCH / f"m96-depth{depth}.cert.json"
        analyze = run(analyzer_cmd(depth) + [str(cert)])
        if analyze.returncode != 0:
            print(f"FAILED analyzer depth {depth}: {analyze.stderr}")
            return 1
        check = run(["lake", "exe", "certcore", "check", str(IMP), str(cert)])
        expected_ok = depth > 0
        if expected_ok and (check.returncode != 0 or "accept" not in check.stdout):
            print(f"FAILED depth {depth}: expected accept, got {check.stdout}{check.stderr}")
            return 1
        if not expected_ok and check.returncode == 0:
            print(f"FAILED depth 0: expected reject, got accept")
            return 1
        verdict = "accept" if check.returncode == 0 else "reject"
        size = cert.stat().st_size
        rows.append({"depth": depth, "labels": 2 ** depth, "cert_bytes": size, "verdict": verdict})
        print(f"depth {depth}: labels={2 ** depth} bytes={size} {verdict}")

    with (RESULTS / "m96.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=["depth", "labels", "cert_bytes", "verdict"])
        writer.writeheader()
        writer.writerows(rows)
    print("ok: depth 0 rejected; depth 1/2 accepted")
    return 0


if __name__ == "__main__":
    sys.exit(main())
