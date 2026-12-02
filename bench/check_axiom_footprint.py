#!/usr/bin/env python3
"""M11.4/M12: enforce the exact trusted theorem footprints."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "lean" / "CertCore" / "Audit.lean"
EXPECTED = "propext, Quot.sound"
NAMES = ("check_sound", "run_sound", "runEdges_run")


def main() -> int:
    run = subprocess.run(
        ["lake", "env", "lean", str(AUDIT)],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if run.returncode != 0:
        print(f"FAILED: audit exited {run.returncode}\n{run.stderr}")
        return 1
    text = run.stdout + run.stderr
    for name in NAMES:
        match = re.search(
            rf"'CertCore(?:\.CFG)?\.{name}' depends on axioms: \[(.*?)\]", text
        )
        if not match:
            print(f"FAILED: no {name} axiom line in audit output")
            return 1
        footprint = match.group(1).strip()
        if footprint != EXPECTED:
            print(f"FAILED: {name} footprint changed: [{footprint}]")
            return 1
        print(f"ok: {name} axiom footprint [{footprint}]")
    for forbidden in ("sorryAx", "Classical.choice"):
        if forbidden in text:
            print(f"FAILED: audit contains {forbidden}")
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
