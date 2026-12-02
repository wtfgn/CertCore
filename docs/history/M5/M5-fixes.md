# M5 review fixes

This document records the fixes applied after [`M5-review.md`](M5-review.md).

## Verdict

The M5 exit blockers are fixed:

- G2 now has a **10/10** analyzer→checker corpus with a corrupted-certificate
  rejection.
- The repair loop has a **successful edge-diagnostic case** as well as the
  documented coverage second-rejection case.
- A combined **G2 CI job** builds Lean and Haskell and runs the corpus, the
  differential and repair.
- The repair CLI is working-directory independent.
- Stale M5.5/M5.6/bench documentation is updated.

Two limits remain deliberate/recorded: coverage is not in the G2 corpus because
the analyzer cannot prove its assertion, and M5.7 does not differentially test
Boolean/guard composites or widening.

## F1 — G2 corpus

Added `examples/g2/` with ten verified programs:

| Program | Cert bytes |
|---|---:|
| g2-add | 485 |
| g2-add2 | 487 |
| g2-array-index | 481 |
| g2-array-len | 407 |
| g2-const | 351 |
| g2-const2 | 353 |
| g2-div | 489 |
| g2-div2 | 495 |
| g2-skip | 259 |
| g2-sub | 485 |

`bench/run_g2.py`:

1. emits each AST with `certcore ast` and compares it with the checked-in
   `.ast.json`;
2. runs `certcore-analyze`;
3. runs `certcore check` and requires `accept`;
4. checks a deliberately corrupted hash is rejected;
5. exercises the edge-repair success fixture.

Result:

```text
accept: g2-add ... g2-sub (10 programs)
reject: corrupted hash (exit 2)
repair: edge diagnostic accepted after one reduced-precision retry
ok: 10 G2 programs accepted end-to-end
```

Raw result: [`bench/results/g2.csv`](../../../bench/results/g2.csv).
Details: [`M5-G2.md`](M5-G2.md).

## F2 — repair success

`certcore-repair` now reduces **all reachable states to top** on the retry (the
diagnostic point is reported, but the fallback is certificate-wide). The new
fixture `examples/repair-edge.imp`:

```text
x := 5; if (x > 3) { y := 1; } else { y := 2; }
```

is initially rejected with `edge point=1`; the retry is accepted:

```text
accept after reduced-precision repair (diagnostic point 1)
```

Coverage remains the honest second-failure case: top cannot prove a safety
assertion. The repair fixture is not one of the 10 G2 programs.

## F3 — CI

Added a combined `g2` job to `.github/workflows/ci.yml`:

- installs Lean and GHC/cabal;
- builds both;
- runs `bench/run_g2.py`;
- runs `bench/diff_transfer.py --count 1000 --seed 2027`;
- runs the repair success case.

The existing Haskell job is renamed from “M5.0 schema/hash gate” to
“Haskell analyzer scaffold”.

## F4 — differential scope

M5.7b’s harness now covers interval operations plus random `Expr`/`Abs`
state/expression evaluation. It still does **not** cover Boolean/guard
composites or widening; those remain recorded in `M5.7.md`. The G2 CI job runs
the harness, so random primitive/eval divergence is no longer local-only.

## F5 — documentation drift

- `M5.5.md`: 58 jobs; M5.6/M5.7/G2 marked as subsequent completed milestones.
- `M5.6.md`: 58 jobs; successful `repair-edge` case; cwd behavior; M5.7 complete.
- `bench/README.md`: state/expression differential, G2 runner/results.
- README status now says G2 passing.

## F6 — coverage precision

Coverage is **not** counted as verified. Its certificate is still rejected at
`safety point=4`; the precision limitation is documented in `M5-G2.md` and
`M5.6.md`. Improving interval refinement is future precision work, not a
protocol/soundness fix.

## F7 — repair working directory

`certcore-repair` now:

- resolves the repository root by walking up for `lakefile.toml`;
- converts program/AST/certificate arguments to absolute paths;
- runs `lake` with the resolved root as `cwd`.

Verified from `haskell/`:

```console
$ cd haskell
$ cabal run certcore-repair -- ../examples/golden.imp \
    ../examples/golden.ast.json ../scratch/golden.cert.json
accept
```

## F8/F9 — merge gate and labels

The M5 review itself is the merge gate; merge/tag remains pending approval.
Label-drop repair is still deferred to M9.3; flat labels are the v1 contract.

## Verification

| Check | Result |
|---|---|
| `lake build` | 58 jobs |
| Lean tests | 34/34 |
| G2 corpus | 10/10 accepted |
| Corrupted certificate | exit 2 |
| Repair success case | accepted after one retry |
| 1000 random differential cases | matched |
| Repair from `haskell/` | accepted |
| CI jobs | lean + haskell + g2 |
