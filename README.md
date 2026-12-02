# CertCore

**A verified certificate kernel for abstract interpretation.**
An untrusted analyzer proposes an inductive invariant; a small Lean checker
decides whether it proves the program safe.

| | |
|---|---|
| Release | **`m12`** (final artifact) |
| Trusted core | Lean 4.36.0, no Mathlib (`lean/CertCore/`) |
| Untrusted | Haskell analyzer (`haskell/`), Python benchmark harness (`bench/`) |
| Interface | JSON certificates, [`docs/specs/certificate-v1.md`](docs/specs/certificate-v1.md) |
| Status | **Complete under the amended DoD**; T8 and 25/30 are explicit post-month deviations |
| Licence | MIT |

The checker proves `check_sound`: if `check D p cert = .ok`, then
`Program.safe p` by a kernel-checked theorem. The analyzer is outside the TCB; a
bug there can cause a rejection or a bad candidate, not an accepted unsafe
program.

## Verified at M12

| Check | Result |
|---|---|
| Lean build | 67 jobs |
| Lean tests | 40/40 |
| `sorry` in trusted tree | none |
| `check_sound`, `run_sound`, `runEdges_run` axioms | exactly `[propext, Quot.sound]` |
| Mutation fuzz | 10,000 / **0 accepted / 0 crashes** |
| Frontier | 31/90 configurations; **12/30 unique**; 0 unsafe accepted |
| Rejected-safe rows | 35; 10 safe programs never certified |
| Demo | 1.52 s local, 1.39 s release clone |
| Clean clone | build, Haskell build, suite, axiom, triage, fuzz, plot, frontier, G2, demo |

T1–T6, T9 and T10 are proved. T3 is proved in the **edge-annotated**
`runEdges` form; `runEdges_run` projects it to ordinary `run`. T7 and T8 are
post-month.

## Quick start

With [elan](https://github.com/leanprover/elan) installed:

```console
$ lake build
$ lake exe certcore check examples/golden.imp examples/golden.cert.json
accept
$ lake env lean lean/CertCore/Audit.lean
```

The audit should show `check_sound`, `run_sound` and `runEdges_run` at
`[propext, Quot.sound]`, with no `sorryAx` or `Classical.choice`.

## Reproduce from a clean clone

```console
$ git clone https://github.com/wtfgn/CertCore.git
$ cd CertCore
$ git checkout m12
$ lake build
$ lake exe certcore check examples/golden.imp examples/golden.cert.json
$ cd haskell && cabal build all && cabal run certcore-ast-check -- --selftest && cd ..
$ python bench/check_suite.py
$ python bench/check_axiom_footprint.py
$ python bench/triage_mutations.py
$ python bench/fuzz_certs.py --count 10000 --seed 2026
$ python bench/run_frontier.py
$ python bench/demo.py
```

Prerequisites: Lean 4.36.0 via elan; GHC 9.10.3; cabal 3.12.1+; Python 3.10+
with only the standard library. The frontier needs the Haskell analyzer built
first. Full tested instructions: [`docs/release/M12/M12.4.md`](docs/release/M12/M12.4.md).

Harness commands write fresh CSVs/SVGs under `bench/results/`; run them in a
clean clone if you want to preserve the checked-in timings.

## Documentation

Current documents are organized under [`docs/`](docs/README.md):

| Area | Documents |
|---|---|
| **Core** | [`THEOREMS`](docs/core/THEOREMS.md), [`TCB`](docs/core/TCB.md), [`known-gaps`](docs/core/known-gaps.md), [`NONGOALS`](docs/core/NONGOALS.md) |
| **Specs** | [`certificate-v1`](docs/specs/certificate-v1.md), [`ast-json`](docs/specs/ast-json.md), [`imp-syntax`](docs/specs/imp-syntax.md) |
| **Release** | [`RELEASE`](docs/release/RELEASE.md), [`FINAL-review`](docs/release/FINAL-review.md), [`M12-DoD`](docs/release/M12-DoD.md), [`M12-review`](docs/release/M12-review.md) |
| **M12 detail** | [`M12.1`](docs/release/M12/M12.1.md), [`M12.2`](docs/release/M12/M12.2.md), [`M12.3`](docs/release/M12/M12.3.md), [`M12.4`](docs/release/M12/M12.4.md), [`T3-analysis`](docs/release/M12/T3-analysis.md) |
| **Paper/demo** | [`paper-draft`](docs/paper/paper-draft.md), [`demo`](docs/release/demo.md) |
| **History** | [`history/`](docs/history/) — frozen M1–M11 snapshots, **not current status** |

## Repository layout

```text
lean/        trusted kernel, interval domain, checker, proofs, tests
haskell/     untrusted analyzer, repair loop, wire helpers
bench/       suite, frontier harness, mutation fuzzer, plot, demo
examples/    .imp fixtures and golden certificates
docs/        core/specs/release/paper/history hierarchy
```

`lean/CertCore` is the TCB. `haskell/` and `bench/` are outside it; the checker
re-decodes and re-verifies every certificate.

## Limits of this release

- **T8 (`encode_accepts`) is post-month.** No invariant encoder exists;
  `CertJson.encode` is only the wire encoder. The checker is sound but not
  proved two-sided in the T8 sense.
- **Only 12/30 unique programs are certified** (31/90 configurations). The
  original DoD asked for 25/30; the accepted amendment records the gap.
- **C3 is routing-only**, not a production `D × Flat(K)` product.
- **T7 (reduced product) is post-month.**
- Frontier timings are single-run; fuzzing is malformed-heavy; the paper is an
  8-page-target draft, not venue-typeset.
- Original §14 DoD: **8/10**; amended DoD: **10/10 with the T8 and 25/30
  deviations**. See [`M12-DoD`](docs/release/M12-DoD.md).

## Release

- [`docs/release/RELEASE.md`](docs/release/RELEASE.md) — claims, deviations,
  reproduction and post-month queue.
- [`docs/release/FINAL-review.md`](docs/release/FINAL-review.md) — whole-project
  final review.
- Tag `m12` is the frozen artifact.

## Licence

MIT.
