# CertCore — M12 release

| | |
|---|---|
| Release | `m12` |
| Artifact | CertCore certificate kernel, analyzer, benchmark/fuzz harness |
| Base | `m11` @ `9ef43ec` |
| Status | complete under the amended DoD |
| Frozen | yes, after this tag |

## What this release is

A certificate kernel for abstract interpretation:

- Lean 4 trusted checker and decoder, no Mathlib;
- Haskell untrusted analyzer and certificate emitter;
- 30-program, 5-family benchmark suite;
- 90-configuration label-depth frontier;
- 10,000-mutation certificate fuzzer;
- paper draft, demo and clean-clone reproduction.

An accepted certificate means `Program.safe p` by `check_sound`, assuming the
Lean kernel and the trusted semantics. The analyzer is outside the TCB.

## Verified claims

- `check_sound`, `run_sound` and `CFG.runEdges_run` audit at
  `[propext, Quot.sound]`; exact gates are in CI.
- No `sorry` in the trusted tree; 67-job build, 40/40 Lean tests.
- T1–T6, T9 and T10 proved; T3 proved in the **edge-annotated** `runEdges` form.
- 10,000 mutations: **0 accepted, 0 crashes**.
- Frontier: **31/90 configurations accepted**, **12/30 unique programs**,
  0 accepted unsafe; 35 rejected-safe rows, 10 never-certified.
- Demo: 1.52 s (local test), 1.39 s in the release clone.
- Clean clone at `56d555d` passed build, Haskell build, suite, axiom, triage,
  fuzz, plot, frontier, G2 and demo.

## Explicit deviations

- **T8 (`encode_accepts`) is post-month.** No invariant encoder exists;
  `CertJson.encode` is only the wire encoder.
- **T7 (reduced product) is post-month.**
- The original DoD asked for ≥25/30 unique programs; the measured artifact
  certifies **12/30** and reports the frontier honestly.
- **C3 is routing-only**, not a production `D × Flat(K)` product.
- Frontier timings are single-run; fuzz distribution is malformed-heavy.
- The paper is an 8-page-target draft, not venue-typeset.

The original §14 checklist passes 8/10; the accepted amended DoD passes 10/10
with the deviations above. See `M12-DoD.md`.

## Reproduce

```console
$ git clone https://github.com/wtfgn/CertCore.git
$ cd CertCore
$ lake build
$ lake exe certcore check examples/golden.imp examples/golden.cert.json
$ cd haskell && cabal build all && cd ..
$ python bench/check_suite.py
$ python bench/check_axiom_footprint.py
$ python bench/triage_mutations.py
$ python bench/fuzz_certs.py --count 10000 --seed 2026
$ python bench/run_frontier.py
$ python bench/demo.py
```

Full clean-clone detail: `M12.4.md`. Demo transcript: `demo.md`. Paper:
`paper-draft.md`. TCB: `TCB.md`. Final review: `FINAL-review.md`.

## Post-month queue

1. T8 invariant encoder/`encode_accepts`.
2. Relational or array-content analyzer precision toward 25/30.
3. T7 reduced product.
4. Paper venue formatting/citations.
5. Longer-run timing and fuzz-distribution rebalancing.

No further work is required for this release.
