#!/usr/bin/env python3
"""M11.3: repeat the compiled ble benchmark and write a CSV."""

from __future__ import annotations

import argparse
import csv
import re
import statistics
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "bench" / "results"
LINE = re.compile(r"^(interval|abs) ns=(\d+) checks=(\d+)$")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("--n", type=int, default=50_000_000)
    ap.add_argument("--label", default="before")
    args = ap.parse_args()
    rows = []
    for run in range(args.runs):
        proc = subprocess.run(
            ["lake", "exe", "certcore-bench", str(args.n)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            print(f"FAILED: benchmark exit {proc.returncode}\n{proc.stderr}")
            return 1
        for line in proc.stdout.splitlines():
            m = LINE.match(line.strip())
            if not m:
                continue
            kind, ns, checks = m.group(1), int(m.group(2)), int(m.group(3))
            rows.append(
                {
                    "label": args.label,
                    "run": run + 1,
                    "kind": kind,
                    "n": checks,
                    "ns": ns,
                    "ns_per_check": round(ns / checks, 4),
                }
            )
    if len(rows) != args.runs * 2:
        print("FAILED: unexpected benchmark output")
        return 1
    RESULTS.mkdir(parents=True, exist_ok=True)
    out = RESULTS / f"ble_{args.label}.csv"
    with out.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)
    for kind in ("interval", "abs"):
        vals = [r["ns_per_check"] for r in rows if r["kind"] == kind]
        print(
            f"{args.label} {kind}: median {statistics.median(vals):.4f} ns/check "
            f"({len(vals)} runs)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
