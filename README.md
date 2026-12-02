# CertCore

**A verified certificate kernel for abstract interpretation.**
Precision is purchasable with certificate bytes, at a fixed trusted computing base.

| | |
|---|---|
| Status | **M12 complete under amended DoD.** T3 proved edge-annotated; T8 post-month; 12/30 unique, 31/90 configurations. M12.2 paper, M12.3 demo, M12.4 clean-clone reproduction done. C3 remains narrowed. |
| Trusted core | Lean 4 (`lean/CertCore/`), no Mathlib |
| Untrusted | Haskell analyzer (M5), Python experiment harness (M10) |
| Interface | JSON certificates, `docs/certificate-v1.md` |
| Licence | MIT |

An untrusted analyzer computes an invariant map and emits a certificate; a small
Lean checker validates it against the operational semantics. If the checker
accepts, the program is safe — as a kernel-checked theorem, not an assertion.

The whole design is one sentence: **move every source of cleverness outside the
trusted base, and make the certificate the only interface.**

## Quick start

The toolchain is pinned by `lean-toolchain` (Lean 4.36.0). With
[elan](https://github.com/leanprover/elan) installed:

```console
$ lake build
Build completed successfully.

$ lake exe certcore check examples/golden.imp examples/golden.cert.json
accept

$ lake env lean lean/CertCore/Audit.lean    # trusted axiom audit incl. check_sound; every line [propext, Quot.sound] or smaller
```

## Reproduce from a clean clone

The full tested instructions are in [`docs/M12.4.md`](docs/M12.4.md). The short
path:

```console
$ git clone https://github.com/wtfgn/CertCore.git
$ cd CertCore
$ lake build
$ lake exe certcore check examples/golden.imp examples/golden.cert.json
accept

$ cd haskell && cabal build all && cabal run certcore-ast-check -- --selftest && cd ..
$ python bench/check_suite.py
$ python bench/check_axiom_footprint.py
$ python bench/triage_mutations.py
$ python bench/fuzz_certs.py --count 10000 --seed 2026
$ python bench/plot_frontier.py
$ python bench/analyze_failures.py
$ python bench/run_frontier.py
$ python bench/demo.py
```

Prerequisites: Lean 4.36.0 via elan, GHC 9.10.3 + cabal 3.12.1+, Python 3.10+
standard library only. No Mathlib, no pip packages. `run_frontier.py` needs the
Haskell side built first.

## Layout

| Path | Role | Trusted? |
|---|---|---|
| `lean/CertCore/I32.lean` | signed 32-bit integers; checked and wrapping arithmetic | **yes** (M1.1) |
| `lean/CertCore/Semantics.lean` | syntax, state, `eval`, `compile`, `step`, `run`/`Safe`, `edges`, `CFG.WF`/`compile_wf`, `step_edge`, `Program.WF`/`compileChecked` (M1.2–M1.8), T1/T2 proved (M1.9–M1.10) | **yes** |
| `lean/CertCore/Domain.lean` | `CertDomain` interface, combinators | **yes** (M2, M6) |
| `lean/CertCore/Product.lean` | componentwise product `CertDomain`, T6 | **yes** (M6) |
| `lean/CertCore/Label.lean` | finite flat label carrier, equality inclusion | **yes** (M9.1) |
| `lean/CertCore/Instrumented.lean` | branch-history instrumented step, T9 lemmas | **yes** (M9.2) |
| `lean/CertCore/LabelProduct.lean` | `D × Flat(K)` M6 product instance | **yes** (M9.4) |
| `lean/CertCore/Domain/Interval.lean` | interval value type, membership, inclusion/T4a, join/T4b and top (M2.1–M2.5) | **yes** |
| `lean/CertCore/Domain/IntervalTransfer.lean` | checked endpoint arithmetic (`add`/`sub`), T4c (M2.6) | **yes** |
| `lean/CertCore/Domain/IntervalArrays.lean` | abstract array state, `lenInterval`, `idxWithin` and its soundness (M2.7) | **yes** |
| `lean/CertCore/Domain/IntervalInstance.lean` | assembled `CertDomain` instance: support-restricted `evalExprAbsOn`/`assignAbsOn`, `ble`/`top`/`join`/`transfer`, `entails`, `initOf`, `P_step` (M2.8/F1/F3/F6) | **yes** |
| `lean/CertCore/Cert.lean` | indexed certificate type (M3.1) | **yes** |
| `lean/CertCore/Json.lean` | minimal JSON AST and canonical renderer (M4.1) | **yes** |
| `lean/CertCore/CertJson.lean` | interval-certificate encoder (M4.1) | **yes** |
| `lean/CertCore/Check.lean` | three obligation families, typed diagnostic | **yes** (M3) |
| `lean/CertCore/Proofs.lean` | T5 checker-soundness proof | **yes** |
| `lean/CertCore/Json.lean`, `CertJson.lean`, `CertDecode.lean` | JSON AST, encoder, total decoder (M4.1–M4.2) | **yes** |
| `lean/CertCore/ImpParser.lean` | `.imp` frontend parser (M4.5a) | **yes** |
| `lean/CertCore/Sha256.lean`, `AstJson.lean` | canonical AST JSON + `program_hash` (M4.5a) | **yes** |
| `lean/CertCore/Cli.lean` | `certcore check` CLI (M4.5b) | **yes** |
| `lean/CertCore/Audit.lean` | `#print axioms` for the trusted lemmas including `check_sound`; CI fails on `Classical.choice`/`sorryAx` | **yes** |
| `haskell/` | M5 complete analyzer/emitter/repair and differential transfer CLI | no (M5) |
| `examples/` | `.imp` benchmark programs | no (M1.11, M10.1) |
| `bench/` | harness, mutation fuzzer, plotting | no (M10) |
| `docs/` | plan, roadmap, theorems, TCB, format | — |

## The trust boundary

Trusted: the Lean kernel and its toolchain, the compiler/CFG (written in Lean so
the TCB is one language; the parser arrives at M4.5), the semantics, the
certificate decoder, the checker, and the one generic soundness theorem.
Untrusted: everything that proposes invariants. A buggy widening yields a
rejected certificate, never a wrong verdict. See [`docs/TCB.md`](docs/TCB.md)
and the audit command above.

## Documents

- [`docs/introduction.md`](docs/introduction.md) — a from-zero introduction to the ideas and jargon
- [`docs/certcore-project-plan.md`](docs/certcore-project-plan.md) — the *what* and *why*
- [`docs/certcore-roadmap.md`](docs/certcore-roadmap.md) — the *when*; it governs scheduling
- [`docs/THEOREMS.md`](docs/THEOREMS.md) — the theorem contract, T1–T10
- [`docs/M12.1.md`](docs/M12.1.md) — M12.1 theorem reconciliation: T3 proved edge-annotated, T8 post-month
- [`docs/paper-draft.md`](docs/paper-draft.md) — M12.2 eight-page paper draft
- [`docs/M12.2.md`](docs/M12.2.md) — M12.2 scope and limitations
- [`docs/M12.4.md`](docs/M12.4.md) — M12.4 clean-clone reproduction and tested commands
- [`docs/M12-review.md`](docs/M12-review.md) — M12 final review: complete under amended DoD
- [`docs/M12-DoD.md`](docs/M12-DoD.md) — DoD amendment: T8 and 25/30 explicit deviations
- [`docs/FINAL-review.md`](docs/FINAL-review.md) — whole-project final review and release verdict
- [`docs/RELEASE.md`](docs/RELEASE.md) — M12 release note, claims, deviations and reproduction
- [`docs/M12.3.md`](docs/M12.3.md) — M12.3 demo script and 1.52 s transcript
- [`docs/certificate-v1.md`](docs/certificate-v1.md) — the wire format
- [`docs/ast-json.md`](docs/ast-json.md) — canonical AST JSON used for `program_hash`
- [`docs/imp-syntax.md`](docs/imp-syntax.md) — the `.imp` surface syntax
- [`docs/NONGOALS.md`](docs/NONGOALS.md) — the scope fence
- [`docs/known-gaps.md`](docs/known-gaps.md) — anything not proved, documented
- [`docs/M1-review.md`](docs/M1-review.md) — interim M1 review, with post-review fixes
- [`docs/M2-review.md`](docs/M2-review.md) — interim M2 review: the interval domain, its interface gaps, and the decisions behind it
- [`docs/M3-review.md`](docs/M3-review.md) — interim M3 review: T5 status, checker cost, label and v1 conformance findings
- [`docs/M4-review.md`](docs/M4-review.md) — interim M4 review: wire/decoder/T10, parser points, labels and CLI contract
- [`docs/M4-fixes.md`](docs/M4-fixes.md) — M4 review fixes: hash binding, UTF-8, parser points and CLI exit paths
- [`docs/M5.0.md`](docs/M5.0.md) — frontend AST emitter and Haskell schema/hash scaffold
- [`docs/M5.1.md`](docs/M5.1.md) — typed Haskell AST, parser and canonical writer
- [`docs/M5.2.md`](docs/M5.2.md) — mirrored interval/array transfer and transfer self-tests
- [`docs/M5.3.md`](docs/M5.3.md) — CFG lowering, edges and the worklist fixpoint
- [`docs/M5.4.md`](docs/M5.4.md) — threshold widening and loop convergence
- [`docs/M5.5.md`](docs/M5.5.md) — v1 certificate emitter and analyzer executable
- [`docs/M5.6.md`](docs/M5.6.md) — one-retry reduced-precision repair loop
- [`docs/M5.7.md`](docs/M5.7.md) — randomized Lean/Haskell interval/state/expression differential
- [`docs/M5-review.md`](docs/M5-review.md) — interim M5 review: G2 corpus, repair evidence, CI and differential scope
- [`docs/M5-G2.md`](docs/M5-G2.md) — G2 corpus, runner, results and coverage limits
- [`docs/M5-fixes.md`](docs/M5-fixes.md) — fixes applied after the M5 review
- [`docs/M6.md`](docs/M6.md) — product combinator, T6 and isolated-precision test
- [`docs/M6-review.md`](docs/M6-review.md) — interim M6 review: T6, zero Check diff and product-entailment precision
- [`docs/M6-fixes.md`](docs/M6-fixes.md) — structural product conjunction and verification
- [`docs/M9.1.md`](docs/M9.1.md) — finite flat label carrier and equality inclusion
- [`docs/M9.2.md`](docs/M9.2.md) — branch-history instrumented step and T9 lemmas
- [`docs/M9.3.md`](docs/M9.3.md) — T9 label simulation, projection/lift/errors
- [`docs/M9.4.md`](docs/M9.4.md) — `D × Flat(K)` instance and routing boundary
- [`docs/M9.5.md`](docs/M9.5.md) — depth flag, certificate sizes and routing boundary
- [`docs/M9.6.md`](docs/M9.6.md) — label-aware demo: depth 0 rejects, depth 2 accepts
- [`docs/M9-review.md`](docs/M9-review.md) — interim M9 review: demo success vs. product/T9 integration gap
- [`docs/M9-fixes.md`](docs/M9-fixes.md) — T9/routing bridge and narrowed C3 scope
- [`docs/M9-followups.md`](docs/M9-followups.md) — post-`m9` backlog: product integration, label differential, repair
- [`docs/M9-F4A.md`](docs/M9-F4A.md) — label-aware differential: templates, expectations and limits
- [`docs/M9-F1A-design.md`](docs/M9-F1A-design.md) — decision: routing-only C3; product integration deferred
- [`docs/M9-F7A.md`](docs/M9-F7A.md) — label-aware repair
- [`docs/M9-F6A.md`](docs/M9-F6A.md) — entry-label/bot/reachability contract
- [`docs/M10.1.md`](docs/M10.1.md) — 30-program / 5-family benchmark suite
- [`docs/M10.2.md`](docs/M10.2.md) — analyzer→checker frontier harness and CSV
- [`docs/M10.3.md`](docs/M10.3.md) — 10,000-mutation certificate fuzzer
- [`docs/M10.4.md`](docs/M10.4.md) — frontier SVG/summary and interpretation
- [`docs/M10.5.md`](docs/M10.5.md) — rejected-safe failure analysis and bot-edge fix
- [`docs/M10-review.md`](docs/M10-review.md) — M10/G3 review after the bot-edge fix
- [`docs/M11.1.md`](docs/M11.1.md) — mutation-fuzz triage
- [`docs/M11.2.md`](docs/M11.2.md) — adversarial decoder tests
- [`docs/M11.3.md`](docs/M11.3.md) — dynamic `ble` benchmark and inline pass
- [`docs/M11.3-review.md`](docs/M11.3-review.md) — post-measurement review: dynamic benchmark + inline accepted
- [`docs/M11.4.md`](docs/M11.4.md) — exact `check_sound` axiom CI gate
- [`docs/M11-review.md`](docs/M11-review.md) — M11 review: exit met, M11.3 closed by measurement
- [`docs/TCB.md`](docs/TCB.md) — final trusted-computing-base page
- [`docs/prior-art.md`](docs/prior-art.md) — what is borrowed, what is ours

## Historical exhaustive gate list

The authoritative tested path is [`docs/M12.4.md`](docs/M12.4.md). The list below
is retained as a historical per-file inventory; it predates M11 and omits the
adversarial decoder/triage gates, so do not treat it as the release checklist.

```console
$ lake build                                     # must succeed, no warnings
$ lake env lean lean/Tests/I32.lean              # executable boundary tests
$ lake env lean lean/Tests/Syntax.lean           # syntax-layer checks
$ lake env lean lean/Tests/State.lean            # state-layer checks
$ lake env lean lean/Tests/Eval.lean             # evaluation checks
$ lake env lean lean/Tests/Step.lean             # CFG/step checks
$ lake env lean lean/Tests/Run.lean              # run/Safe checks
$ lake env lean lean/Tests/Edges.lean            # edge-projection checks
$ lake env lean lean/Tests/Compile.lean          # maxPoint + CFG well-formedness
$ lake env lean lean/Tests/Examples.lean         # example-program checks
$ lake env lean lean/Tests/Interval.lean          # interval-type checks
$ lake env lean lean/Tests/Gamma.lean             # interval-membership checks
$ lake env lean lean/Tests/Ble.lean               # interval-inclusion checks
$ lake env lean lean/Tests/BleSound.lean          # inclusion-soundness checks
$ lake env lean lean/Tests/Join.lean              # convex-hull join checks
$ lake env lean lean/Tests/Top.lean               # top-element checks
$ lake env lean lean/Tests/Transfer.lean          # arithmetic-transfer checks
$ lake env lean lean/Tests/Arrays.lean            # array read/len and bounds checks
$ lake env lean lean/Tests/Instance.lean          # assembled CertDomain checks
$ lake env lean lean/Tests/Interface.lean         # checker-interface fields (F1)
$ lake env lean lean/Tests/Demo.lean              # guard refinement + singleton division (F3)
$ lake env lean lean/Tests/IntervalUnit.lean      # ten hand-computed interval cases
$ lake env lean lean/Tests/Certificate.lean       # certificate-type checks (M3.1)
$ lake env lean lean/Tests/Diagnostic.lean        # typed diagnostic checks (M3.2)
$ lake env lean lean/Tests/CheckSkeleton.lean     # checker lookup/shape checks (M3.3)
$ lake env lean lean/Tests/CheckInit.lean         # init-obligation checks (M3.4)
$ lake env lean lean/Tests/CheckEdges.lean        # edge-obligation checks (M3.5)
$ lake env lean lean/Tests/CheckSafety.lean       # safety-obligation checks (M3.6)
$ lake env lean lean/Tests/Golden.lean            # golden accept + check_sound (M3.9)
$ lake env lean lean/Tests/CertJson.lean           # certificate JSON encoder (M4.1)
$ lake env lean lean/Tests/CertDecode.lean         # total certificate decoder (M4.2)
$ lake env lean lean/Tests/CertRoundTrip.lean      # canonical wire round-trip (M4.4)
$ lake env lean lean/Tests/ImpParser.lean          # .imp frontend parser (M4.5a)
$ lake env lean lean/Tests/AstJson.lean            # canonical AST JSON/SHA-256 (M4.5a)
$ lake env lean lean/Tests/JsonUtf8.lean            # UTF-8/unicode JSON strings (M4 fix)
$ lake exe certcore ast examples/golden.imp > /tmp/golden.ast.json
$ lake exe certcore hash examples/golden.imp
$ cd haskell && cabal run certcore-ast-check -- ../examples/golden.ast.json facbbeada6507313585570694208ab2bce4bc710b429bfde27509a4df3d98c47
$ grep -rnE '\bsorry\b' lean --include='*.lean'  # must print nothing
$ lake env lean lean/CertCore/Audit.lean         # trusted footprint incl. check_sound; CI fails on Classical.choice/sorryAx
```
