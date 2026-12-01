#!/usr/bin/env python3
"""M11.4: fail if check_sound's axiom footprint changes.

Runs the audit script and requires exactly:

    'CertCore.check_sound' depends on axioms: [propext, Quot.sound]
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "lean" / "CertCore" / "Audit.lean"
EXPECTED = "propext, Quot.sound"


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
    match = re.search(
        r"'CertCore\.check_sound' depends on axioms: \[(.*?)\]", text
    )
    if not match:
        print("FAILED: no CertCore.check_sound axiom line in audit output")
        return 1
    footprint = match.group(1).strip()
    if footprint != EXPECTED:
        print(f"FAILED: check_sound footprint changed: [{footprint}]")
        return 1
    for forbidden in ("sorryAx", "Classical.choice"):
        if forbidden in text:
            print(f"FAILED: audit contains {forbidden}")
            return 1
    print(f"ok: check_sound axiom footprint [{footprint}]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
