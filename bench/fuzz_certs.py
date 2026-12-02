#!/usr/bin/env python3
"""M10.3: mutation fuzzer for the certificate decoder/checker.

Generates 10,000 mutated certificates from the accepted golden certificate,
checks them in one trusted batch process, and requires zero accepts and zero
crashes.

Usage:
    python bench/fuzz_certs.py --count 10000 --seed 2026
"""

from __future__ import annotations

import argparse
import copy
import csv
import json
import os
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASE_CERT = ROOT / "examples" / "golden.cert.json"
GOLDEN_IMP = ROOT / "examples" / "golden.imp"
SCRATCH = ROOT / "scratch" / "fuzz-certs"
RESULTS = ROOT / "bench" / "results"


def json_text(obj: object) -> str:
    return json.dumps(obj, separators=(",", ":"))


def wrong_value(rng: random.Random, forbidden: int) -> int:
    while True:
        n = rng.randint(-100, 100)
        if n != forbidden:
            return n


def mutate(rng: random.Random, strategy: int, base: dict, base_text: str) -> str:
    if strategy == 0:
        obj = copy.deepcopy(base)
        h = obj["program_hash"]
        obj["program_hash"] = ("0" if h[0] != "0" else "1") + h[1:]
        return json_text(obj)
    if strategy == 1:
        obj = copy.deepcopy(base)
        obj["format"] = "certcore/0"
        return json_text(obj)
    if strategy == 2:
        obj = copy.deepcopy(base)
        obj["domain"] = {"kind": "octagon"}
        return json_text(obj)
    if strategy == 3:
        obj = copy.deepcopy(base)
        obj["labels"] = {"kind": "flat", "size": 1, "scheme": "branch-history"}
        return json_text(obj)
    if strategy == 4:
        obj = copy.deepcopy(base)
        obj["labels"] = {"kind": "flat", "size": 0, "scheme": "none"}
        return json_text(obj)
    if strategy == 5:
        obj = copy.deepcopy(base)
        obj["labels"] = {"kind": "flat", "size": 65, "scheme": "branch-history"}
        return json_text(obj)
    if strategy == 6:
        obj = copy.deepcopy(base)
        del obj["format"]
        return json_text(obj)
    if strategy == 7:
        obj = copy.deepcopy(base)
        obj["extra"] = 1
        return json_text(obj)
    if strategy == 8:
        obj = copy.deepcopy(base)
        obj["entry"]["point"] = 999
        return json_text(obj)
    if strategy == 9:
        obj = copy.deepcopy(base)
        obj["entry"]["label"] = 5
        return json_text(obj)
    if strategy == 10:
        obj = copy.deepcopy(base)
        for s in obj["states"]:
            if s["point"] == 1:
                s["state"] = {"kind": "bot"}
                break
        return json_text(obj)
    if strategy == 11:
        obj = copy.deepcopy(base)
        n = wrong_value(rng, 4)
        for s in obj["states"]:
            if s["point"] == 1:
                s["state"]["vars"]["x"] = {"lo": n, "hi": n}
                break
        return json_text(obj)
    if strategy == 12:
        obj = copy.deepcopy(base)
        n = wrong_value(rng, 2)
        for s in obj["states"]:
            if s["point"] == 2:
                s["state"]["vars"]["y"] = {"lo": n, "hi": n}
                break
        return json_text(obj)
    if strategy == 13:
        obj = copy.deepcopy(base)
        n = wrong_value(rng, 0)
        obj["entry"]["state"]["vars"]["x"] = {"lo": n, "hi": n}
        return json_text(obj)
    if strategy == 14:
        obj = copy.deepcopy(base)
        for s in obj["states"]:
            if s["point"] == 1:
                s["state"]["vars"]["x"] = {"lo": 5, "hi": 4}
                break
        return json_text(obj)
    if strategy == 15:
        obj = copy.deepcopy(base)
        for s in obj["states"]:
            if s["point"] == 1:
                s["state"]["vars"]["z"] = {"lo": 0, "hi": 0}
                break
        return json_text(obj)
    if strategy == 16:
        obj = copy.deepcopy(base)
        for s in obj["states"]:
            if s["point"] == 1:
                s["state"]["mem"] = {"0": {"lo": 0, "hi": 0}}
                break
        return json_text(obj)
    if strategy == 17:
        obj = copy.deepcopy(base)
        obj["states"].append(copy.deepcopy(obj["states"][0]))
        return json_text(obj)
    if strategy == 18:
        obj = copy.deepcopy(base)
        for s in obj["states"]:
            if s["point"] == 1:
                s["state"]["kind"] = "bogus"
                break
        return json_text(obj)
    if strategy == 19:
        obj = copy.deepcopy(base)
        for s in obj["states"]:
            if s["point"] == 1:
                s["state"]["vars"]["x"] = {"lo": 0, "hi": "bad"}
                break
        return json_text(obj)
    if strategy == 20:
        return base_text[:-1]
    if strategy == 21:
        return base_text + "x"
    if strategy == 22:
        # Duplicate top-level field; decoder rejects duplicate/extra fields.
        return base_text[:-1] + ',"format":"certcore/1"}'
    if strategy == 23:
        return "null"
    if strategy == 24:
        return "{}"
    raise AssertionError(strategy)


def checker_base() -> list[str]:
    """The trusted checker invocation; `CERTCORE_CHECK` overrides `lake exe`."""
    override = os.environ.get("CERTCORE_CHECK", "")
    if override:
        return override.split()
    return ["lake", "exe", "certcore"]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=10000)
    ap.add_argument("--seed", type=int, default=2026)
    args = ap.parse_args()
    if args.count <= 0:
        print("FAILED: count must be positive")
        return 1
    base_text = BASE_CERT.read_text(encoding="utf-8")
    base = json.loads(base_text)
    rng = random.Random(args.seed)
    SCRATCH.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    texts = []
    strategies = []
    for i in range(args.count):
        strategy = i % 25
        texts.append(mutate(rng, strategy, base, base_text))
        strategies.append(strategy)
    cases_path = SCRATCH / "cases.json"
    cases_path.write_text(json.dumps(texts), encoding="utf-8")
    run = subprocess.run(
        checker_base() + ["check-batch", str(GOLDEN_IMP), str(cases_path)],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if run.returncode != 0:
        print(f"FAILED: batch checker exited {run.returncode}\n{run.stderr}")
        return 1
    lines = [line.strip() for line in run.stdout.splitlines() if line.strip()]
    if len(lines) != args.count:
        print(f"FAILED: expected {args.count} results, got {len(lines)} (crash?)")
        return 1
    accepts = [i for i, line in enumerate(lines, start=1) if line == "accept"]
    malformed = sum(1 for line in lines if line == "malformed")
    rejected = sum(1 for line in lines if line == "reject")
    if accepts:
        print(f"FAILED: {len(accepts)} mutated certificates accepted: {accepts[:10]}")
        return 1
    print(
        f"ok: {args.count} mutations, 0 accepts, {rejected} rejects, "
        f"{malformed} malformed (seed {args.seed})"
    )
    with (RESULTS / "mutation.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(
            f, fieldnames=["seed", "mutations", "accepts", "rejects", "malformed", "crashes"]
        )
        writer.writeheader()
        writer.writerow(
            {
                "seed": args.seed,
                "mutations": args.count,
                "accepts": 0,
                "rejects": rejected,
                "malformed": malformed,
                "crashes": 0,
            }
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
