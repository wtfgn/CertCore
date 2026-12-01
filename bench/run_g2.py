#!/usr/bin/env python3
"""G2 end-to-end corpus: Lean AST emitter -> Haskell analyzer -> Lean checker.

Usage (from the repository root):

    python bench/run_g2.py

The Haskell command can be overridden with CERTCORE_ANALYZE; by default it uses
cabal in haskell/.
"""

from __future__ import annotations

import csv
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROGRAMS = sorted((ROOT / "examples" / "g2").glob("*.imp"))
SCRATCH = ROOT / "scratch" / "g2"
RESULTS = ROOT / "bench" / "results"


def command_for_analyzer() -> list[str]:
    override = os.environ.get("CERTCORE_ANALYZE", "")
    if override:
        return override.split()
    return [
        "cabal",
        "--project-dir=haskell",
        "run",
        "certcore-analyze",
        "--offline",
        "--",
    ]


def run(cmd: list[str], expect: int | None = 0) -> subprocess.CompletedProcess:
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if expect is not None and proc.returncode != expect:
        raise SystemExit(
            f"command failed ({proc.returncode}): {' '.join(map(str, cmd))}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def main() -> int:
    if len(PROGRAMS) < 10:
        print(f"FAILED: G2 needs at least 10 programs, found {len(PROGRAMS)}")
        return 1
    SCRATCH.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    analyzer = command_for_analyzer()

    rows = []
    for imp in PROGRAMS:
        name = imp.stem
        ast = SCRATCH / f"{name}.ast.json"
        cert = SCRATCH / f"{name}.cert.json"
        fixture = imp.with_suffix(".ast.json")

        # The emitted AST must equal the checked-in canonical fixture.
        proc = run(["lake", "exe", "certcore", "ast", str(imp)])
        emitted = proc.stdout.encode("utf-8")
        fixture_bytes = fixture.read_bytes()
        if emitted != fixture_bytes:
            print(f"FAILED: {name}: emitted AST differs from {fixture}")
            return 1
        ast.write_bytes(fixture_bytes)

        run(analyzer + [str(ast), str(cert)])
        check = run(
            ["lake", "exe", "certcore", "check", str(imp), str(cert)],
            expect=None,
        )
        if check.returncode != 0 or "accept" not in check.stdout:
            print(
                f"FAILED: {name}: checker exit {check.returncode}\n"
                f"stdout:\n{check.stdout}\nstderr:\n{check.stderr}"
            )
            return 1
        rows.append(
            {
                "program": name,
                "cert_bytes": cert.stat().st_size,
                "verdict": "accept",
            }
        )
        print(f"accept: {name} ({cert.stat().st_size} bytes)")

    # G2 also requires at least one deliberately corrupted certificate rejected.
    corrupted = run(
        [
            "lake",
            "exe",
            "certcore",
            "check",
            "examples/golden.imp",
            "examples/golden-bad-hash.cert.json",
        ],
        expect=None,
    )
    if corrupted.returncode == 0:
        print("FAILED: corrupted-hash certificate was accepted")
        return 1
    print(f"reject: corrupted hash (exit {corrupted.returncode})")

    repair_override = os.environ.get("CERTCORE_REPAIR", "")
    repair_base = (
        repair_override.split()
        if repair_override
        else [
            "cabal",
            "--project-dir=haskell",
            "run",
            "certcore-repair",
            "--offline",
            "--",
        ]
    )
    repair = run(
        repair_base
        + [
            "examples/repair-edge.imp",
            "examples/repair-edge.ast.json",
            str(SCRATCH / "repair-edge.cert.json"),
        ]
    )
    if "accept" not in repair.stdout:
        print(f"FAILED: repair fixture was not accepted\n{repair.stdout}")
        return 1
    if "accept after reduced-precision repair" in repair.stdout:
        print("repair: edge diagnostic accepted after one reduced-precision retry")
    else:
        print("repair: fixture accepted without retry (bot-aware edge rule)")

    with (RESULTS / "g2.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=["program", "cert_bytes", "verdict"])
        writer.writeheader()
        writer.writerows(rows)

    print(f"ok: {len(rows)} G2 programs accepted end-to-end")
    return 0


if __name__ == "__main__":
    sys.exit(main())
