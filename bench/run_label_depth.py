#!/usr/bin/env python3
"""M9.5: analyze the golden program at label depths 0/1/2 and check each cert.

Usage (from the repository root):

    python bench/run_label_depth.py

The analyzer command can be overridden with CERTCORE_ANALYZE.
"""

from __future__ import annotations

import csv
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRATCH = ROOT / "scratch" / "label-depth"
RESULTS = ROOT / "bench" / "results"
GOLDEN_AST = ROOT / "examples" / "golden.ast.json"
GOLDEN_IMP = ROOT / "examples" / "golden.imp"


def analyzer_cmd(depth: int) -> list[str]:
    override = os.environ.get("CERTCORE_ANALYZE", "")
    base = (
        override.split()
        if override
        else [
            "cabal",
            "--project-dir=haskell",
            "run",
            "certcore-analyze",
            "--offline",
            "--",
        ]
    )
    return base + ["--depth", str(depth), str(GOLDEN_AST)]


def run(cmd: list[str], expect: int = 0) -> subprocess.CompletedProcess:
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if expect >= 0 and proc.returncode != expect:
        raise SystemExit(
            f"command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def main() -> int:
    SCRATCH.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    rows = []
    previous = 0
    for depth in (0, 1, 2):
        cert = SCRATCH / f"golden-depth{depth}.cert.json"
        run(analyzer_cmd(depth) + [str(cert)])
        check = run(
            ["lake", "exe", "certcore", "check", str(GOLDEN_IMP), str(cert)],
            expect=-1,
        )
        if check.returncode != 0 or "accept" not in check.stdout:
            print(f"FAILED depth {depth}: {check.stdout}{check.stderr}")
            return 1
        size = cert.stat().st_size
        if size <= previous:
            print(f"FAILED depth {depth}: certificate did not grow ({size} <= {previous})")
            return 1
        previous = size
        rows.append({"depth": depth, "labels": 2 ** depth, "cert_bytes": size, "verdict": "accept"})
        print(f"depth {depth}: labels={2 ** depth} bytes={size} accept")

    with (RESULTS / "labels.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=["depth", "labels", "cert_bytes", "verdict"])
        writer.writeheader()
        writer.writerows(rows)
    print("ok: depth certificates accepted and bytes grow monotonically")
    return 0


if __name__ == "__main__":
    sys.exit(main())
