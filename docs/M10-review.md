# CertCore — Interim Review at M10

| | |
|---|---|
| Reviewed | 2026-12-01 |
| Milestone | **M10 — benchmarks and experiment / G3** |
| Branch / commit | `exp/frontier` at the post-M10.5 bot fix |
| Suite | 30 programs / 5 families; 22 safe, 8 unsafe |
| Frontier | 90 configurations; **31 accepts**, 0 unsafe accepted |
| Never certified | 10 safe programs |
| Mutation fuzz | 10,000 mutations; **0 accepts, 0 crashes** |
| Plot | `bench/results/frontier.svg` |
| Merge state | `exp/frontier` is ahead of local `main`; no M10 tag yet |
| Verdict | **M10’s engineering exit is met after the bot-edge fix.** Merge/tag M10 as a measurement milestone; keep the fuzzer-distribution and timing caveats. |

This review covers M10.1–M10.5 plus the bot-aware edge fix. No new benchmark
programs were added during the fix; the suite and its semantic expectations are
unchanged.

---

## 1. G3 status

| G3 requirement | Result |
|---|---|
| Plot exists | ✅ `frontier.svg` + summary CSV |
| Raw CSV checked in | ✅ `frontier.csv`, suite manifest |
| Mutation fuzz 0/10,000 | ✅ 0 accepts, 0 crashes |
| No unsafe accepted | ✅ 0 soundness violations |
| Failure analysis | ✅ 35 rejected-safe rows, 10 never-certified |

The plot is not “all green”: 10 safe programs remain uncertified at every depth.
That is a recorded frontier, not a hidden failure.

---

## 2. What M10 delivers

| Subtask | Result |
|---|---|
| M10.1 | 30-program suite, 5 families, canonical ASTs, semantic manifest |
| M10.2 | analyzer→checker CSV with verdicts/bytes/times |
| M10.3 | batch checker + 10,000-mutation fuzzer |
| M10.4 | dependency-free SVG plot + summary |
| M10.5 | category/one-line failure analysis |
| bot fix | `isBot` domain field; bot-aware edge rule; T5 repaired |

## 3. Strengths

1. The suite keeps **8 unsafe** programs and 10 never-certified safe programs;
   it is not tuned to the analyzer.
2. The fuzzer is fast because it uses a trusted batch checker; 10,000 cases run
   in ~1.5s.
3. The bot fix is principled: an edge into bot is skipped only when
   `D.isBot expected`, with `isBot_sound` and a T5 case split.
4. The frontier is reproducible from CSV with no plotting dependency.
5. No unsafe program was accepted in any run.

## 4. Findings

### M10-F1 — bot-edge rejection (fixed)

Before the fix:

- 42 rejected-safe rows / 13 never-certified;
- 10 depth-2 rows failed with `edge … target state is bot`;
- depth-2 frontier was understated.

Fix:

- added `CertDomain.isBot`/`isBot_sound`;
- interval, product and flat instances implement it;
- `checkEdgeLabels` skips a bot target only when `D.isBot expected`;
- `checkEdges_ok` returns a disjunction, and `step_progress` uses
  `isBot_sound` to rule out the impossible concrete edge;
- T5/build/tests/audit pass.

After: 31 accepts, 35 rejected-safe, 10 never-certified. `abs`, `if-bot-arm`,
and depth-2 `array-loop` are now accepted.

### M10-F2 — fuzzer is skewed toward malformed input (open, medium)

10,000 mutations: 8,400 malformed, 1,600 semantic rejects. The zero-accept
property is strong for the decoder/view, but the semantic checker gets fewer
samples than the raw count suggests. A future fuzzer should rebalance toward
well-formed hash-valid mutations.

### M10-F3 — timing methodology (open, medium)

Analyze/check times are single wall-clock runs including process startup; no
repetitions or confidence intervals. The plot’s checker-flatness claim is
suggestive, not statistically measured.

### M10-F4 — manual semantic expectations (open, low/medium)

The 22/8 classifications are human-reviewed. They are not independently
oracle-checked. The never-certified list should be re-reviewed before the paper
uses the safe count.

### M10-F5 — C3 remains narrowed (known)

M10 measures routing/labels, not a production `D × Flat(K)` instantiation.
Label-depth results must be described as routing depth, per `M9-F1A-design.md`.

### M10-F6 — branch state / tagging (process)

`exp/frontier` is ahead of local `main`; `origin/main` is behind. M10 has no tag
yet. Merge/tag after this review.

## 5. Reproductions

```console
$ python bench/check_suite.py
ok: 30 programs, 5 families, 22 safe / 8 unsafe, canonical ASTs

$ python bench/run_frontier.py
ok: wrote 90 rows; 31 accepts; 0 soundness violations

$ python bench/fuzz_certs.py --count 10000 --seed 2026
ok: 10000 mutations, 0 accepts, 1600 rejects, 8400 malformed (seed 2026)

$ python bench/plot_frontier.py
depth 0: accepted=9/22 median_bytes=491 median_check_ms=231.26
depth 1: accepted=10/22 median_bytes=650.0 median_check_ms=228.73
depth 2: accepted=12/22 median_bytes=1167.5 median_check_ms=227.53

$ python bench/analyze_failures.py
ok: 35 rejected-safe rows, 10 never-certified safe programs
```

## 6. Recommendation

Merge/tag M10 as a measurement milestone **after** committing the bot fix and
refreshed artifacts. Do not claim C3; do not claim statistical checker timing.
Before the write-up, schedule:

1. rebalance mutation fuzzer toward semantic well-formed cases;
2. repeat timing runs;
3. independently review the safe/unsafe manifest;
4. keep the C3 wording narrowed.

## 7. Review method

- Read M10.1–M10.5, the bot-aware domain/checker/T5 changes, and all CSVs/docs.
- Ran suite validation, frontier, fuzzer, plot, failure analysis, Lean tests and
  audit; verified no unsafe acceptance and no mutation acceptance/crash.
- No new benchmark programs were added in this review.
