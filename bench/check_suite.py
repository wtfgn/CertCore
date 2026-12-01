#!/usr/bin/env python3
"""Validate the M10.1 benchmark suite.

Checks manifest cardinality/families/fields, required source/AST files, and that
each AST fixture is byte-identical to the Lean emitter.
"""

from __future__ import annotations

import csv
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUITE = ROOT / "bench" / "suite"
MANIFEST = SUITE / "manifest.csv"
FAMILIES = {"straight-line", "loops", "arrays", "path-sensitive", "kernels"}


def main() -> int:
    rows = list(csv.DictReader(MANIFEST.open(encoding="utf-8")))
    if len(rows) != 30:
        print(f"FAILED: expected 30 programs, found {len(rows)}")
        return 1
    names = [r["name"] for r in rows]
    if len(set(names)) != len(names):
        print("FAILED: duplicate program names")
        return 1
    families = {r["family"] for r in rows}
    if families != FAMILIES:
        print(f"FAILED: families {sorted(families)} != {sorted(FAMILIES)}")
        return 1
    for family in FAMILIES:
        count = sum(1 for r in rows if r["family"] == family)
        if count != 6:
            print(f"FAILED: family {family} has {count} programs, expected 6")
            return 1
    for row in rows:
        name = row["name"]
        if row["expected_safety"] not in {"safe", "unsafe", "unknown"}:
            print(f"FAILED {name}: bad expected_safety")
            return 1
        if row["depth_target"] not in {"0", "1", "2"}:
            print(f"FAILED {name}: bad depth_target")
            return 1
        imp = SUITE / row["family"] / f"{name}.imp"
        ast = SUITE / row["family"] / f"{name}.ast.json"
        if not imp.is_file() or not ast.is_file():
            print(f"FAILED {name}: missing .imp or .ast.json")
            return 1
        proc = subprocess.run(
            ["lake", "exe", "certcore", "ast", str(imp)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            print(f"FAILED {name}: emitter failed\n{proc.stderr}")
            return 1
        if proc.stdout.encode("utf-8") != ast.read_bytes():
            print(f"FAILED {name}: AST fixture is not canonical")
            return 1
    safe = sum(1 for r in rows if r["expected_safety"] == "safe")
    unsafe = sum(1 for r in rows if r["expected_safety"] == "unsafe")
    print(f"ok: 30 programs, 5 families, {safe} safe / {unsafe} unsafe, canonical ASTs")
    return 0


if __name__ == "__main__":
    sys.exit(main())
