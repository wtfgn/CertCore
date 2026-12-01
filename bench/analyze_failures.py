#!/usr/bin/env python3
"""M10.5: explain rejected-safe frontier rows.

Produces:
* bench/results/failures.csv — every rejected safe configuration;
* bench/results/never_certified.csv — safe programs with no accepted depth.
"""

from __future__ import annotations

import csv
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CSV = ROOT / "bench" / "results" / "frontier.csv"
MANIFEST = ROOT / "bench" / "suite" / "manifest.csv"
OUT = ROOT / "bench" / "results" / "failures.csv"
NEVER = ROOT / "bench" / "results" / "never_certified.csv"
LOOPS = {"loop-lower", "loop-exact", "loop-upper", "loop-down", "loop-bad", "loop-div"}
BOT_AT_DEPTH2 = {
    "loop-lower", "loop-exact", "loop-upper", "loop-down", "loop-div",
    "array-loop", "sum-lower", "sum-exact", "gcd", "array-sum",
}


def explanation(program: str, family: str, depth: int, diagnostic: str) -> tuple[str, str]:
    if "target state is bot" in diagnostic:
        if program in {"if-bot-arm", "abs"}:
            return (
                "infeasible-branch-bot",
                "The infeasible arm's target is bot; the checker rejects an edge into an explicit bot cell.",
            )
        if depth == 2 and program in BOT_AT_DEPTH2:
            return (
                "label-guard-bot",
                "At depth 2 the guard outcome is label-specific and infeasible; transfer to the exit/arm is bot, which the checker rejects.",
            )
        return ("edge-bot", "An edge reaches an explicit bot cell.")
    if program == "array-read-store":
        return (
            "array-content-loss",
            "storeAbsOn sets the whole array to top; the subsequent read loses a[0]=7.",
        )
    if program in {"array-loop", "array-sum"}:
        return (
            "array-content-loss",
            "Array store/read is top, so the loop invariant and array contents are lost.",
        )
    if program in LOOPS:
        if depth < 2:
            return (
                "loop-widening",
                "Interval widening/join loses the loop counter relation needed by the assertion.",
            )
        return (
            "label-guard-bot",
            "Label-specific loop guard makes the exit edge infeasible at this depth; target bot is rejected.",
        )
    if program in {"sum-lower", "sum-exact"}:
        return (
            "loop-widening",
            "The loop accumulator relation is lost to widening; depth 2 additionally hits the label bot-edge case.",
        )
    if program == "gcd":
        return (
            "loop-mul-div-precision",
            "Multiplication is top and the loop loses the Euclid invariant; depth 2 additionally hits a label bot-edge.",
        )
    if program == "if-bot-arm":
        return (
            "infeasible-branch-bot",
            "The true arm is infeasible from x=0; its target is bot and the checker rejects the bot edge.",
        )
    if program == "abs":
        return (
            "infeasible-branch-bot",
            "The false arm is infeasible for x=-5; its target is bot and the checker rejects the bot edge.",
        )
    if program == "array-read-store":
        return (
            "array-content-loss",
            "Array store is top; reading a[0] does not recover 7.",
        )
    if program == "if-one":
        return (
            "branch-join",
            "Depth 0 joins x∈[1,2], which does not entail x==1 || x==2; depth 1/2 split it.",
        )
    if program == "if-two-demo":
        return (
            "branch-join",
            "Depth 0/1 lose the two-branch path history; depth 2 keeps four labels and accepts.",
        )
    return ("unknown", "Analyzer imprecision; inspect the diagnostic and transfer.")


def main() -> int:
    rows = list(csv.DictReader(CSV.open(encoding="utf-8")))
    manifest = {r["name"]: r for r in csv.DictReader(MANIFEST.open(encoding="utf-8"))}
    failures = []
    for r in rows:
        if r["expected_safety"] != "safe" or r["verdict"] == "accept":
            continue
        category, why = explanation(
            r["program"], r["family"], int(r["depth"]), r["diagnostic"]
        )
        failures.append(
            {
                "program": r["program"],
                "family": r["family"],
                "depth": r["depth"],
                "labels": r["labels"],
                "diagnostic": r["diagnostic"],
                "category": category,
                "explanation": why,
            }
        )
    with OUT.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(failures[0].keys()))
        writer.writeheader()
        writer.writerows(failures)

    accepted_programs = {
        r["program"] for r in rows if r["verdict"] == "accept"
    }
    never = [r for r in manifest.values() if r["expected_safety"] == "safe" and r["name"] not in accepted_programs]
    with NEVER.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(
            f,
            fieldnames=["name", "family", "expected_safety", "rationale", "arrays", "depth_target"],
        )
        writer.writeheader()
        writer.writerows(never)

    from collections import Counter
    counts = Counter(r["category"] for r in failures)
    print(f"ok: {len(failures)} rejected-safe rows, {len(never)} never-certified safe programs")
    for k, v in sorted(counts.items()):
        print(f"  {k}: {v}")
    print("never certified: " + ", ".join(sorted(r["name"] for r in never)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
