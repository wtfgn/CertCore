#!/usr/bin/env python3
"""F7A: label-aware repair smoke/regression harness.

Cases:
* repair-edge depth 0: reduced-precision repair accepts;
* repair-edge depth 2: label-aware repair accepts;
* golden depth 0: already accepted;
* m96-demo depth 2: already accepted.

Writes bench/results/repair.csv.
"""

from __future__ import annotations

import csv
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRATCH = ROOT / "scratch" / "repair"
RESULTS = ROOT / "bench" / "results"

CASES = [
    ("repair-edge", 0, "examples/repair-edge.imp", "examples/repair-edge.ast.json"),
    ("repair-edge", 2, "examples/repair-edge.imp", "examples/repair-edge.ast.json"),
    ("golden", 0, "examples/golden.imp", "examples/golden.ast.json"),
    ("m96-demo", 2, "examples/m96-demo.imp", "examples/m96-demo.ast.json"),
]


def repair_base() -> list[str]:
    override = os.environ.get("CERTCORE_REPAIR", "")
    if override:
        return override.split()
    return ["cabal", "--project-dir=haskell", "run", "certcore-repair", "--offline", "--"]


def run(cmd: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)


def main() -> int:
    SCRATCH.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    rows = []
    for name, depth, imp, ast in CASES:
        cert = SCRATCH / f"{name}-depth{depth}.cert.json"
        proc = run(repair_base() + ["--depth", str(depth), imp, ast, str(cert)])
        if proc.returncode != 0 or "accept" not in proc.stdout:
            print(
                f"FAILED {name} depth {depth}: repair did not accept\n"
                f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
            )
            return 1
        rows.append(
            {
                "case": name,
                "depth": depth,
                "labels": 2**depth,
                "cert_bytes": cert.stat().st_size,
                "verdict": "accept",
            }
        )
        print(f"accept: {name} depth={depth} ({cert.stat().st_size} bytes)")

    with (RESULTS / "repair.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(
            f, fieldnames=["case", "depth", "labels", "cert_bytes", "verdict"]
        )
        writer.writeheader()
        writer.writerows(rows)
    print("ok: label-aware repair cases accepted")
    return 0


if __name__ == "__main__":
    sys.exit(main())
