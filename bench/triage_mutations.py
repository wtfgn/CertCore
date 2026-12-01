#!/usr/bin/env python3
"""M11.1: gate the mutation-fuzz result and triage accepts/crashes.

Reads bench/results/mutation.csv. Any accepted mutation or crash is a triage
failure: it must become a named regression case before this gate can pass.
"""

from __future__ import annotations

import csv
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MUTATION = ROOT / "bench" / "results" / "mutation.csv"
OUT = ROOT / "bench" / "results" / "mutation_triage.csv"


def main() -> int:
    rows = list(csv.DictReader(MUTATION.open(encoding="utf-8")))
    if not rows:
        print("FAILED: empty mutation.csv")
        return 1
    accepts = sum(int(r["accepts"]) for r in rows)
    crashes = sum(int(r["crashes"]) for r in rows)
    mutations = sum(int(r["mutations"]) for r in rows)
    with OUT.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(
            f, fieldnames=["mutations", "accepts", "crashes", "regressions"]
        )
        writer.writeheader()
        writer.writerow(
            {
                "mutations": mutations,
                "accepts": accepts,
                "crashes": crashes,
                "regressions": 0,
            }
        )
    if accepts or crashes:
        print(
            f"FAILED: {accepts} accepted and {crashes} crash cases need named "
            "regression tests (bench/regressions/)"
        )
        return 1
    print(f"ok: {mutations} mutations, 0 accepts, 0 crashes, 0 regression entries")
    return 0


if __name__ == "__main__":
    sys.exit(main())
