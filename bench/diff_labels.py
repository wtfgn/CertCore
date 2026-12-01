#!/usr/bin/env python3
"""F4A: randomized label-aware Haskell -> Lean differential.

Each generated program is a safe branch template:

* one branch: depth 0 rejects, depth 1/2 accept;
* two branches: depth 0/1 reject, depth 2 accepts.

If Haskell and Lean disagree about the finite label transition, the depth-2
certificate is rejected and this harness fails.

Usage:
    python bench/diff_labels.py --count 20 --seed 2026
"""

from __future__ import annotations

import argparse
import csv
import os
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRATCH = ROOT / "scratch" / "label-diff"
RESULTS = ROOT / "bench" / "results"


def analyzer_base() -> list[str]:
    override = os.environ.get("CERTCORE_ANALYZE", "")
    if override:
        return override.split()
    return ["cabal", "--project-dir=haskell", "run", "certcore-analyze", "--offline", "--"]


def run(cmd: list[str], expect: int | None = 0) -> subprocess.CompletedProcess:
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if expect is not None and proc.returncode != expect:
        raise RuntimeError(
            f"command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def branch_program(rng: random.Random, kind: str, name: str) -> tuple[str, int]:
    v1, v2 = rng.sample(range(1, 50), 2)
    if kind == "one":
        text = (
            "array a[1]; a[0] := 0; x := a[0];\n"
            f"if (x < 1) {{ x := {v1}; }} else {{ x := {v2}; }}\n"
            f"assert (x == {v1} || x == {v2});\n"
        )
        return text, 1
    o1, o2 = rng.sample(range(10, 100), 2)
    values = [v1 + o1, v1 + o2, v2 + o1, v2 + o2]
    disj = " || ".join(f"x == {v}" for v in values)
    text = (
        "array a[1]; a[0] := 0; x := a[0]; y := a[0];\n"
        f"if (x < 1) {{ x := {v1}; }} else {{ x := {v2}; }}\n"
        f"if (y < 1) {{ x := x + {o1}; }} else {{ x := x + {o2}; }}\n"
        f"assert ({disj});\n"
    )
    return text, 2


def expected(kind: str, depth: int) -> str:
    if kind == "one":
        return "reject" if depth == 0 else "accept"
    return "accept" if depth == 2 else "reject"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=20)
    ap.add_argument("--seed", type=int, default=2026)
    args = ap.parse_args()
    if args.count < 2:
        print("FAILED: count must be at least 2")
        return 1
    SCRATCH.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)
    rows = []
    for i in range(args.count):
        kind = "one" if i % 2 == 0 else "two"
        name = f"case-{i:03d}-{kind}"
        imp = SCRATCH / f"{name}.imp"
        ast = SCRATCH / f"{name}.ast.json"
        text, levels = branch_program(rng, kind, name)
        imp.write_text(text, encoding="utf-8")
        emitted = run(["lake", "exe", "certcore", "ast", str(imp)])
        ast.write_text(emitted.stdout, encoding="utf-8")
        for depth in range(levels + 1):
            cert = SCRATCH / f"{name}-depth{depth}.cert.json"
            analyze = run(analyzer_base() + ["--depth", str(depth), str(ast), str(cert)])
            if analyze.returncode != 0:
                print(f"FAILED {name} depth {depth}: analyzer error\n{analyze.stderr}")
                return 1
            check = run(
                ["lake", "exe", "certcore", "check", str(imp), str(cert)],
                expect=None,
            )
            verdict = "accept" if check.returncode == 0 else "reject"
            want = expected(kind, depth)
            if verdict != want:
                print(
                    f"FAILED {name} depth {depth}: want {want}, got {verdict}\n"
                    f"{check.stdout}{check.stderr}"
                )
                return 1
            rows.append(
                {
                    "case": name,
                    "kind": kind,
                    "depth": depth,
                    "labels": 2**depth,
                    "cert_bytes": cert.stat().st_size,
                    "verdict": verdict,
                }
            )
        print(f"ok: {name} (depths 0..{levels})")

    with (RESULTS / "labels_diff.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(
            f, fieldnames=["case", "kind", "depth", "labels", "cert_bytes", "verdict"]
        )
        writer.writeheader()
        writer.writerows(rows)
    print(f"ok: {len(rows)} labeled cases matched expectations (seed {args.seed})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
