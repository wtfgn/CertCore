#!/usr/bin/env python3
"""Random differential test: Lean vs Haskell interval transfer primitives.

The harness generates a deterministic batch of interval operations, sends the
same JSON to both implementations, and compares the parsed results.

Usage (from the repository root):

    python bench/diff_transfer.py --count 500 --seed 2026

The Haskell command can be overridden with CERTCORE_TRANSFER or
--haskell-command. By default it uses cabal in haskell/.
"""

from __future__ import annotations

import argparse
import json
import os
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OPS = ["add", "sub", "mul", "div", "meet", "join", "ble", "refine"]
CMPS = ["eq", "ne", "lt", "le", "gt", "ge"]


def bound(rng: random.Random):
    if rng.random() < 0.20:
        return None
    return rng.randint(-20, 20)


def interval(rng: random.Random):
    if rng.random() < 0.08:
        return {"kind": "bot"}
    lo, hi = bound(rng), bound(rng)
    if lo is not None and hi is not None and lo > hi:
        lo, hi = hi, lo
    return {"lo": lo, "hi": hi}


def expr(rng: random.Random, depth: int, n_arrays: int):
    if depth <= 0:
        kind = rng.choice(["const", "var", "read", "len"])
    else:
        kind = rng.choice(["const", "var", "add", "sub", "mul", "div", "read", "len"])
    if kind == "const":
        return {"kind": "const", "value": rng.randint(-10, 10)}
    if kind == "var":
        return {"kind": "var", "name": rng.choice(VARS)}
    if kind == "len":
        return {"kind": "len", "array": rng.randrange(n_arrays) if n_arrays else 99}
    if kind == "read":
        return {
            "kind": "read",
            "array": rng.randrange(n_arrays) if n_arrays else 99,
            "index": expr(rng, depth - 1, n_arrays),
        }
    return {
        "kind": kind,
        "left": expr(rng, depth - 1, n_arrays),
        "right": expr(rng, depth - 1, n_arrays),
    }


def eval_case(rng: random.Random):
    n_arrays = rng.randint(0, 3)
    arrays = [rng.randint(0, 4) for _ in range(n_arrays)]
    vars = {v: interval(rng) for v in VARS if rng.random() < 0.7}
    mem = {str(i): interval(rng) for i in range(n_arrays) if rng.random() < 0.8}
    return {
        "op": "eval",
        "expr": expr(rng, rng.randint(0, 3), n_arrays),
        "vars": vars,
        "mem": mem,
        "arrays": arrays,
    }

def case(rng: random.Random):
    op = rng.choice(OPS)
    a = interval(rng)
    if op == "refine":
        return {
            "op": "refine",
            "a": a,
            "cmp": rng.choice(CMPS),
            "c": rng.randint(-25, 25),
            "positive": rng.choice([True, False]),
        }
    return {"op": op, "a": a, "b": interval(rng)}


def run(cmd, input_path: Path):
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if proc.returncode != 0:
        raise SystemExit(
            f"command failed ({proc.returncode}): {' '.join(map(str, cmd))}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise SystemExit(
            f"invalid JSON output from {' '.join(map(str, cmd))}: {exc}\n{proc.stdout}"
        )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--count", type=int, default=500)
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument(
        "--haskell-command",
        default=os.environ.get("CERTCORE_TRANSFER", ""),
        help="Haskell transfer executable; default: cabal run",
    )
    args = parser.parse_args()

    rng = random.Random(args.seed)
    cases = [case(rng) for _ in range(args.count)]
    scratch = ROOT / "scratch"
    scratch.mkdir(exist_ok=True)
    req = scratch / "diff_transfer_cases.json"
    req.write_text(json.dumps({"cases": cases}), encoding="utf-8")

    lean = run(["lake", "exe", "certcore", "transfer", str(req)], req)
    if args.haskell_command:
        hcmd = args.haskell_command.split() + [str(req)]
    else:
        hcmd = [
            "cabal",
            "--project-dir=haskell",
            "run",
            "certcore-transfer",
            "--offline",
            "--",
            str(req),
        ]
    haskell = run(hcmd, req)

    if not isinstance(lean, list) or not isinstance(haskell, list):
        print(f"unexpected result shapes: lean={type(lean)} haskell={type(haskell)}")
        return 1
    if len(lean) != len(cases) or len(haskell) != len(cases):
        print(
            f"length mismatch: cases={len(cases)} lean={len(lean)} haskell={len(haskell)}"
        )
        return 1

    mismatches = 0
    for i, (c, l, h) in enumerate(zip(cases, lean, haskell)):
        if l != h:
            mismatches += 1
            print(f"mismatch #{i}: {json.dumps(c)}")
            print(f"  lean:    {json.dumps(l)}")
            print(f"  haskell: {json.dumps(h)}")
            if mismatches >= 10:
                print("stopping after 10 mismatches")
                break

    if mismatches:
        print(f"FAILED: {mismatches} mismatches out of {len(cases)}")
        return 1
    print(f"ok: {len(cases)} random transfer cases matched (seed {args.seed})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
