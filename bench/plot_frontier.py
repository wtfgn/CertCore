#!/usr/bin/env python3
"""M10.4: dependency-free SVG plot of the frontier CSV.

Left panel: accepted safe programs vs median certificate bytes, by depth.
Right panel: median checker time by depth.
"""

from __future__ import annotations

import argparse
import csv
import statistics
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CSV = ROOT / "bench" / "results" / "frontier.csv"
DEFAULT_OUT = ROOT / "bench" / "results" / "frontier.svg"
DEFAULT_SUMMARY = ROOT / "bench" / "results" / "frontier_summary.csv"


def aggregate(rows: list[dict]) -> list[dict]:
    out = []
    for depth in (0, 1, 2):
        rs = [r for r in rows if int(r["depth"]) == depth]
        if len(rs) != 30:
            raise SystemExit(f"depth {depth}: expected 30 rows, found {len(rs)}")
        accepts = [r for r in rs if r["verdict"] == "accept"]
        safe_total = sum(1 for r in rs if r["expected_safety"] == "safe")
        unsafe_total = sum(1 for r in rs if r["expected_safety"] == "unsafe")
        accepted_bytes = [int(r["cert_bytes"]) for r in accepts]
        check_times = [float(r["check_ms"]) for r in rs if r["check_ms"] != ""]
        out.append(
            {
                "depth": depth,
                "labels": 2**depth,
                "safe_total": safe_total,
                "unsafe_total": unsafe_total,
                "accepted": len(accepts),
                "rejected_safe": safe_total - len(accepts),
                "median_bytes": round(statistics.median(accepted_bytes), 1) if accepted_bytes else 0,
                "median_check_ms": round(statistics.median(check_times), 2) if check_times else 0,
            }
        )
    return out


def svg(summary: list[dict]) -> str:
    w, h = 960, 460
    left = 90
    top = 80
    lw, lh = 540, 300
    right = 700
    rw = 200
    rh = 300
    max_bytes = max(s["median_bytes"] for s in summary) or 1
    xmax = max(1000, int(max_bytes * 1.15))
    ymax = 10
    max_check = max(s["median_check_ms"] for s in summary) or 1
    colors = {0: "#1f77b4", 1: "#ff7f0e", 2: "#2ca02c"}
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
        '<rect width="100%" height="100%" fill="white"/>',
        '<text x="480" y="28" text-anchor="middle" font-family="sans-serif" font-size="20" font-weight="bold">CertCore M10.4 frontier</text>',
        '<text x="480" y="50" text-anchor="middle" font-family="sans-serif" font-size="12" fill="#555">safe programs proved vs certificate size, checker time by label depth</text>',
    ]
    # Left panel axes
    parts += [
        f'<line x1="{left}" y1="{top+lh}" x2="{left+lw}" y2="{top+lh}" stroke="#333"/>',
        f'<line x1="{left}" y1="{top}" x2="{left}" y2="{top+lh}" stroke="#333"/>',
        f'<text x="{left+lw/2}" y="{top+lh+42}" text-anchor="middle" font-family="sans-serif" font-size="13">median certificate bytes (accepted safe configs)</text>',
        f'<text x="26" y="{top+lh/2}" transform="rotate(-90 26 {top+lh/2})" text-anchor="middle" font-family="sans-serif" font-size="13">safe programs accepted (of 22)</text>',
    ]
    for i in range(0, 11, 2):
        y = top + lh - (i / ymax) * lh
        parts.append(f'<line x1="{left-6}" y1="{y:.1f}" x2="{left}" y2="{y:.1f}" stroke="#333"/>')
        parts.append(f'<text x="{left-10}" y="{y+4:.1f}" text-anchor="end" font-family="sans-serif" font-size="11">{i}</text>')
    for b in range(0, xmax + 1, 200):
        x = left + (b / xmax) * lw
        parts.append(f'<line x1="{x:.1f}" y1="{top+lh}" x2="{x:.1f}" y2="{top+lh+5}" stroke="#333"/>')
        parts.append(f'<text x="{x:.1f}" y="{top+lh+20}" text-anchor="middle" font-family="sans-serif" font-size="11">{b}</text>')
    pts = []
    for s in summary:
        x = left + (s["median_bytes"] / xmax) * lw
        y = top + lh - (s["accepted"] / ymax) * lh
        pts.append((x, y, s))
    parts.append(
        "<polyline points=\""
        + " ".join(f"{x:.1f},{y:.1f}" for x, y, _ in pts)
        + '" fill="none" stroke="#777" stroke-width="1.5" stroke-dasharray="4 3"/>'
    )
    for x, y, s in pts:
        c = colors[s["depth"]]
        parts.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="7" fill="{c}" stroke="#222"/>')
        parts.append(
            f'<text x="{x+11:.1f}" y="{y-8:.1f}" font-family="sans-serif" font-size="11" fill="#222">'
            f'depth {s["depth"]}: {s["accepted"]}/22, {s["median_bytes"]:.0f} B</text>'
        )
    # Right panel: checker time
    parts += [
        f'<line x1="{right}" y1="{top+rh}" x2="{right+rw}" y2="{top+rh}" stroke="#333"/>',
        f'<line x1="{right}" y1="{top}" x2="{right}" y2="{top+rh}" stroke="#333"/>',
        f'<text x="{right+rw/2}" y="{top+rh+42}" text-anchor="middle" font-family="sans-serif" font-size="13">label depth</text>',
        f'<text x="{right-12}" y="{top+rh/2}" transform="rotate(-90 {right-12} {top+rh/2})" text-anchor="middle" font-family="sans-serif" font-size="12">median checker ms</text>',
    ]
    barw = rw / 5
    for i, s in enumerate(summary):
        bh = (s["median_check_ms"] / max_check) * (rh - 20) if max_check else 0
        x = right + (i + 0.5) * (rw / 3) - barw / 2
        y = top + rh - bh
        parts.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{barw:.1f}" height="{bh:.1f}" fill="{colors[s["depth"]]}" opacity="0.75"/>')
        parts.append(f'<text x="{x+barw/2:.1f}" y="{y-6:.1f}" text-anchor="middle" font-family="sans-serif" font-size="10">{s["median_check_ms"]:.0f}</text>')
        parts.append(f'<text x="{x+barw/2:.1f}" y="{top+rh+18}" text-anchor="middle" font-family="sans-serif" font-size="10">d{s["depth"]}</text>')
    # Footer
    total_safe = summary[0]["safe_total"]
    total_unsafe = summary[0]["unsafe_total"]
    parts.append(
        f'<text x="{left}" y="{h-22}" font-family="sans-serif" font-size="11" fill="#555">'
        f'Semantic expectations: {total_safe} safe, {total_unsafe} unsafe. '
        f'Accepts: {summary[0]["accepted"]}/{summary[1]["accepted"]}/{summary[2]["accepted"]} '
        f'at depths 0/1/2. Rejected-safe rows are frontier data, not hidden.</text>'
    )
    parts.append("</svg>")
    return "\n".join(parts) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--csv", type=Path, default=DEFAULT_CSV)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--summary", type=Path, default=DEFAULT_SUMMARY)
    args = ap.parse_args()
    rows = list(csv.DictReader(args.csv.open(encoding="utf-8")))
    if len(rows) != 90:
        raise SystemExit(f"expected 90 frontier rows, found {len(rows)}")
    summary = aggregate(rows)
    args.summary.parent.mkdir(parents=True, exist_ok=True)
    with args.summary.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(summary[0].keys()))
        writer.writeheader()
        writer.writerows(summary)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(svg(summary), encoding="utf-8")
    print(f"ok: wrote {args.out} and {args.summary}")
    for s in summary:
        print(
            f"depth {s['depth']}: accepted={s['accepted']}/{s['safe_total']} "
            f"median_bytes={s['median_bytes']} median_check_ms={s['median_check_ms']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
