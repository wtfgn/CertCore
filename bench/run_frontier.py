#!/usr/bin/env python3
"""M10.2: analyzer -> checker frontier harness.

Runs every suite program at depths 0/1/2, recording analyzer/checker times,
certificate bytes, verdict and semantic mismatch/soundness violations.
"""

from __future__ import annotations

import argparse
import csv
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUITE = ROOT / "bench" / "suite"
MANIFEST = SUITE / "manifest.csv"
SCRATCH = ROOT / "scratch" / "frontier"
RESULTS = ROOT / "bench" / "results"
FIELDS = [
    "program",
    "family",
    "expected_safety",
    "depth",
    "labels",
    "analyzer_exit",
    "analyze_ms",
    "checker_exit",
    "check_ms",
    "cert_bytes",
    "verdict",
    "diagnostic",
    "semantic_ok",
    "soundness_violation",
]


def analyzer_base() -> list[str]:
    override = os.environ.get("CERTCORE_ANALYZE", "")
    if override:
        return override.split()
    return ["cabal", "--project-dir=haskell", "run", "certcore-analyze", "--offline", "--"]


def checker_base() -> list[str]:
    """The trusted checker invocation.

    Defaults to `lake exe certcore` for a local checkout. In a deployed image the
    binary is prebuilt, so `CERTCORE_CHECK` points at it directly (mirrors
    `CERTCORE_ANALYZE`); the checker itself is unchanged either way.
    """
    override = os.environ.get("CERTCORE_CHECK", "")
    if override:
        return override.split()
    return ["lake", "exe", "certcore"]


def timed(cmd: list[str], timeout: int = 120) -> tuple[subprocess.CompletedProcess | None, float, str]:
    start = time.perf_counter()
    try:
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
        elapsed_ms = (time.perf_counter() - start) * 1000.0
        return proc, elapsed_ms, ""
    except subprocess.TimeoutExpired:
        elapsed_ms = (time.perf_counter() - start) * 1000.0
        return None, elapsed_ms, f"timeout after {timeout}s"


def first_line(s: str) -> str:
    for line in s.splitlines():
        if line.strip():
            return line.strip()
    return ""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--family", default="")
    ap.add_argument("--depths", default="0,1,2")
    args = ap.parse_args()
    depths = [int(x) for x in args.depths.split(",") if x != ""]
    if any(d not in (0, 1, 2) for d in depths):
        print("FAILED: depths must be a subset of 0,1,2")
        return 1
    rows = list(csv.DictReader(MANIFEST.open(encoding="utf-8")))
    if args.family:
        rows = [r for r in rows if r["family"] == args.family]
    if not rows:
        print("FAILED: no suite rows")
        return 1
    SCRATCH.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    out_rows = []
    violations = 0
    for row in rows:
        name = row["name"]
        family = row["family"]
        imp = SUITE / family / f"{name}.imp"
        ast = SUITE / family / f"{name}.ast.json"
        expected = row["expected_safety"]
        for depth in depths:
            cert = SCRATCH / f"{name}-depth{depth}.cert.json"
            if cert.exists():
                cert.unlink()
            analyze, analyze_ms, analyze_timeout = timed(
                analyzer_base() + ["--depth", str(depth), str(ast), str(cert)]
            )
            analyzer_exit = "" if analyze is None else analyze.returncode
            checker_exit = ""
            check_ms = ""
            cert_bytes = 0
            verdict = "analyzer-error"
            diagnostic = analyze_timeout
            if analyze is not None and analyze.returncode == 0 and cert.exists():
                cert_bytes = cert.stat().st_size
                check, check_ms_f, check_timeout = timed(
                    checker_base() + ["check", str(imp), str(cert)]
                )
                check_ms = round(check_ms_f, 3)
                if check is None:
                    verdict = "checker-timeout"
                    diagnostic = check_timeout
                else:
                    checker_exit = check.returncode
                    accepted = check.returncode == 0 and "accept" in check.stdout
                    verdict = "accept" if accepted else "reject"
                    diagnostic = first_line(check.stdout or check.stderr)
            elif analyze is not None and analyze.returncode != 0:
                diagnostic = first_line(analyze.stdout or analyze.stderr)
            semantic_ok = (expected == "safe" and verdict == "accept") or (
                expected == "unsafe" and verdict == "reject"
            )
            soundness_violation = expected == "unsafe" and verdict == "accept"
            if soundness_violation:
                violations += 1
            out_rows.append(
                {
                    "program": name,
                    "family": family,
                    "expected_safety": expected,
                    "depth": depth,
                    "labels": 2**depth,
                    "analyzer_exit": analyzer_exit,
                    "analyze_ms": round(analyze_ms, 3),
                    "checker_exit": checker_exit,
                    "check_ms": check_ms,
                    "cert_bytes": cert_bytes,
                    "verdict": verdict,
                    "diagnostic": diagnostic,
                    "semantic_ok": int(semantic_ok),
                    "soundness_violation": int(soundness_violation),
                }
            )
            print(
                f"{name:24s} depth={depth} labels={2**depth} "
                f"analyze={out_rows[-1]['analyze_ms']}ms check={check_ms}ms "
                f"bytes={cert_bytes} {verdict}"
            )

    with (RESULTS / "frontier.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS)
        writer.writeheader()
        writer.writerows(out_rows)
    accepts = sum(1 for r in out_rows if r["verdict"] == "accept")
    print(f"ok: wrote {len(out_rows)} rows; {accepts} accepts; {violations} soundness violations")
    if violations:
        print("FAILED: checker accepted an unsafe program")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
