# CertCore — Interim Review at M5

| | |
|---|---|
| Reviewed | 2026-11-30 |
| Milestone | **M5 — Haskell analyzer / differential** |
| Branch / commit | `feat/haskell-analyzer` @ `9796583` (`M5.7b: random state/expression differential`) |
| Build | `lake build` green, 58 jobs |
| Lean tests | 34/34 |
| Haskell | cabal build green; self-test `typed/transfer/cfg/widen`; 1000 random differential cases matched |
| End-to-end | golden certificate accepted; coverage certificate rejected at `safety point=4` |
| Merge state | 9 commits ahead of `main` (`b0a0532`, tagged `m4`); unmerged, unpushed |
| Verdict | **M5 is a coherent analyzer stack, but G2 is not met.** The golden path works end-to-end; the required 10-program corpus, a successful repair case, combined CI, and several contract/docs updates are still missing. Do not merge/tag M5 as complete yet. |

This review is based on reading the M5.0–M5.7b Haskell modules, the certificate
emitter and repair loop, the Lean transfer CLI, the differential harness, the M5
docs and CI, building both trees, running the 34 Lean tests, the Haskell
self-test, the golden analyzer/checker path, the repair loop and the 1000-case
differential. No Lean/Haskell source was changed for this review; only this
document and the README docs-index entry are new.

---

## 0. Executive summary

- **The architecture is the intended one.** The analyzer is in Haskell, the
  checker is in Lean, and the only connection is the v1 JSON certificate. The
  typed AST parser and canonical writer agree with the Lean emitter at the byte
  level.
- **The golden path works.** Haskell `certcore-analyze` emits a certificate for
  `examples/golden.imp`; the Lean `certcore check` accepts it with matching
  `program_hash`. This is the first real end-to-end analyzer result.
- **M5.6 repair is implemented but not demonstrated as a success.** The loop
  parses a diagnostic point, replaces that state with top and retries once.
  Coverage reaches the retry but still fails the safety obligation; there is no
  case where the retry turns a rejection into an acceptance.
- **G2 is not met.** G2 requires 10 benchmark programs verified end-to-end and
  at least one corrupted certificate rejected. The repo has five `.imp`
  examples, and only the golden one is analyzer→checker verified. There is no
  `bench/results/` dataset.
- **CI has not caught up.** The Haskell job is still named “M5.0 schema/hash
  gate”; it builds and runs `certcore-ast-check`, but not
  `certcore-analyze`, `certcore-repair`, or the differential harness. The Lean
  job has no Haskell toolchain. A combined job is required for G2.
- **M5.7 is now substantial** (interval + random states/expressions), but it is
  local-only and does not cover Boolean/guard composites or widening.

**Bottom line.** M5 is a strong engineering skeleton with a working golden path.
It is not yet the G2 milestone. The next work should be corpus + CI + a real
repair success case, not more infrastructure.

---

## 1. What M5 delivers

| Subtask | Delivered | Evidence |
|---|---|---|
| M5.0 | canonical AST emitter + cabal scaffold | `certcore ast`, `examples/golden.ast.json` |
| M5.1 | typed AST, parser, canonical writer | `Ast.hs`, byte-identical golden/coverage |
| M5.2 | interval/array transfer | `Interval.hs`, `Transfer.hs`, transfer self-test |
| M5.3 | CFG/worklist | `Cfg.hs`, `cfg: ok` |
| M5.4 | threshold widening | `widen`, loop convergence |
| M5.5 | certificate emitter | `Cert.hs`, `certcore-analyze`; golden accepted |
| M5.6 | one-retry repair | `certcore-repair`; coverage retry exercised |
| M5.7 | random differential | `certcore transfer`, `certcore-transfer`, 1000 cases |

The golden certificate is the important result:

```console
$ cabal run certcore-analyze -- ../examples/golden.ast.json cert.json
$ lake exe certcore check examples/golden.imp cert.json
accept
```

---

## 2. Strengths

1. **Canonical AST agreement is tested, not assumed.** The Haskell parser
   re-renders the exact bytes and hash; golden and coverage fixtures are checked.
2. **The transfer mirror is substantial.** Interval construction, I32 checked
   arithmetic, meet/join/ble, guard refinement, array support, expression
   evaluation and CFG edges all exist on the Haskell side.
3. **Widening is sound by construction and tested for loop convergence.** The
   threshold set is finite; lower/upper bounds only loosen.
4. **The certificate emitter follows v1’s top/bot/sparse rules**, and the
   golden certificate is accepted by the trusted checker.
5. **M5.7b is a real random differential** over interval primitives and
   state/expression evaluation, with 1000 matching cases.
6. **The trust boundary remains clean.** Haskell is untrusted; T5/T10 are
   untouched and the checker remains the acceptor.

---

## 3. Findings

### M5-F1 (High) — G2 is not met: no 10-program corpus, no end-to-end set

G2’s exit is “10 benchmark programs verified end-to-end (Haskell emits, Lean
accepts); at least one certificate deliberately corrupted and rejected.”

Current corpus:

- `examples/*.imp`: safe, div-zero, array-overflow, golden, coverage — five,
  not ten;
- only **golden** is analyzer→checker accepted;
- coverage is rejected at `safety point=4`;
- `bench/results/` does not exist.

The corrupted-certificate rejection is covered (M4 decoder table and golden-bad
fixtures), but the 10 accepted programs are not.

**Recommendation.** Assemble a 10-program corpus (loops, arrays, guards, division,
assertions), run the actual Haskell→Lean path on each, and record verdicts. Do
not call M5 complete before this.

### M5-F2 (High/Medium) — M5.6 repair has no successful repair evidence

`certcore-repair` is real code: it analyzes, runs `certcore check`, parses
`point=…`, inserts `topAbs` at that point, re-emits and retries. But:

- golden accepts **without** exercising the retry;
- coverage **does** exercise the retry and still rejects;
- no case demonstrates a rejection becoming an acceptance.

Moreover, dropping to top is the wrong direction for a safety failure; it can
help an edge-inclusion diagnostic, but it cannot prove a stronger safety
predicate. The retry is honest and limited, but it is not a working repair
strategy in the current corpus.

**Recommendation.** Add at least one edge-diagnostic case that top-repair fixes,
or redesign the retry as a precision adjustment (e.g. re-run with lower widening
or a stronger analyzer state) and test both success and second-failure paths.
Keep label-drop explicitly deferred to M9.3.

### M5-F3 (Medium) — CI still stops at the M5.0 scaffold

CI’s Haskell job is named `Haskell schema/hash gate (M5.0)` and only runs
`certcore-ast-check` plus the self-test. It does **not** run:

- `certcore-analyze` on the golden/coverage AST;
- `certcore-repair`;
- `bench/diff_transfer.py`.

The Lean job has no Haskell toolchain, so the end-to-end analyzer→checker path
is not exercised in CI. The M5.5/M5.6/M5.7 code is therefore local-only.

**Recommendation.** Add a combined job that installs Lean and GHC/cabal, builds
both, runs golden analyzer→checker, a repair case, and the differential harness.
If a full combined job is too slow, at minimum run the Haskell analyzer and
diff harness in a job that also has a prebuilt Lean executable/artifact.

### M5-F4 (Medium) — M5.7 differential scope and CI

M5.7b now covers interval operations and random `Expr`/`Abs` states, which is a
real improvement. It still does not differentially test:

- Boolean conditions (`and`/`or`/`not` on intervals);
- composite `refineAbs` (only primitive `refine`);
- widening containment/iteration;
- generated certificates through the checker.

It is also not in CI. The docs state this, so it is not hidden, but it means the
differential cannot catch divergence in the parts most likely to matter for
branching programs.

**Recommendation.** Add Boolean/guard cases and random `widen` containment tests,
then wire the harness into the combined CI job.

### M5-F5 (Medium) — documentation drift after the M5.5–M5.7 work

Concrete drift:

- `docs/M5.5.md`: says `lake build` 55 jobs and lists M5.6/M5.7 as deferred;
  both are now implemented (build is 58).
- `docs/M5.6.md`: says `lake build` 55 jobs and “M5.7’s differential test is still
  needed”; M5.7 is now implemented.
- `bench/README.md`: calls the differential an “interval differential”; M5.7b
  now includes state/expression eval.
- CI’s Haskell job name still says M5.0.

**Recommendation.** Update these to the final M5 state before merge; otherwise
the thesis/reviewer sees contradictory status.

### M5-F6 (Medium) — coverage is a real analyzer precision failure

The coverage certificate is emitted with sparse/top states and is rejected at
`safety point=4`. The worklist/widening loses the assertion’s variable
relationship. M5.6’s top retry cannot fix this. This is not a soundness bug, but
it is exactly the kind of program G2 needs.

**Recommendation.** Choose benchmark programs the current interval analysis can
actually prove, or improve refinement/transfer for the coverage pattern before
including it in the 10-program set. Do not silently count coverage as verified.

### M5-F7 (Low/Medium) — repair/checker working-directory fragility

`certcore-repair` invokes `lake exe certcore check` from its current working
directory. The command only works when run from the repository root; the
Haskell README example runs `cabal` from `haskell/`. A user following the local
example can see a “diagnostic has no point” or malformed path instead of a
clean result.

**Recommendation.** Resolve the repository root or accept explicit
`--lean-root/--lake` paths, and document the required working directory.

### M5-F8 (Low) — no M5 merge/tag gate is defined

The branch is unmerged, which is correct for review, but there is no M5 review
checklist equivalent to M3/M4. This document is that gate; merge/tag should wait
for F1–F5.

### M5-F9 (Low) — M5.6 repair does not parse labels

The CLI parser extracts `point=` but not `label=`; flat labels make this harmless
today, but M9.3 will need label-aware repair. Record this with the other label
deferrals.

---

## 4. Reproductions

### 4.1 Golden end-to-end

```console
$ cd haskell
$ cabal run certcore-analyze -- ../examples/golden.ast.json cert.json
$ lake exe certcore check examples/golden.imp cert.json
accept
```

The certificate carries `facbbe…c47`, matching the Lean `program_hash`.

### 4.2 Coverage rejection / repair retry

```console
$ certcore-repair examples/coverage.imp examples/coverage.ast.json cert.json
repair: second check failed (exit ExitFailure 1)
reject: safety point=4 label=0 detail=safety predicate not entailed
```

The first diagnostic is parsed (`point=4`), the state is dropped to top, and the
second check still fails. This is a successful exercise of the **retry path**,
but not a successful repair.

### 4.3 Missing corpus

```console
$ (Get-ChildItem examples -Filter *.imp).Count
5
```

G2 requires 10 verified programs. `bench/results/` is absent.

### 4.4 CI does not run the analyzer/repair/harness

The Haskell job name is still `Haskell schema/hash gate (M5.0)` and its steps are
`cabal build`, `certcore-ast-check --selftest`, golden/coverage AST, malformed
AST. No `certcore-analyze`, `certcore-repair`, or `diff_transfer.py`.

### 4.5 Documentation drift

`docs/M5.5.md` and `docs/M5.6.md` still report 55 jobs and “M5.7 still needed”;
the final build is 58 and M5.7 is implemented.

---

## 5. What is not a bug

- **The Haskell analyzer being wrong is not a soundness hole.** The Lean checker
  remains the acceptor; M5.7 exists to find divergence.
- **The golden-only acceptance is not a certificate-emitter bug.** The emitter is
  accepted on golden; coverage is an analysis precision failure.
- **The local `CABAL_DIR`/`--builddir` workaround is a sandbox artifact**, not a
  product requirement. CI uses a normal cabal directory.
- **M5.7’s parsed-JSON comparison is appropriate**; object key order is not part
  of certificate semantics.
- **Label dropping in M5.6 is correctly deferred** until M9.3; flat labels are a
  v1 restriction.

---

## 6. Recommended order before merge/tag

1. **M5-F1:** assemble and run the 10-program G2 corpus end-to-end; record
   verdicts and at least one corrupted rejection.
2. **M5-F2:** add a successful repair case (edge diagnostic) or improve the retry
   strategy; keep the second-failure path tested.
3. **M5-F3:** add a combined Lean+Haskell CI job for analyzer, repair and the
   differential harness.
4. **M5-F4:** add Boolean/guard and widening differential cases.
5. **M5-F5/F7:** update stale docs and make the repair CLI’s working-directory
   contract explicit.
6. Re-run build, tests, audit, analyzer/checker, repair, differential; then
   review this document, merge and tag M5.

---

## 7. Review method

- Read all M5 Haskell modules (`Json`, `Ast`, `Interval`, `Transfer`, `Cfg`,
  `Cert`, `Analyze`, `Repair`, `Transfer`), the Lean transfer CLI, the harness,
  M5.0–M5.7 docs, README, Haskell README and CI.
- `lake build` (58 jobs), 34 Lean tests, Haskell cabal build and self-test,
  golden analyzer→checker, repair golden/coverage, and
  `python bench/diff_transfer.py --count 1000 --seed 2027`.
- Inspected CI steps and the example corpus.
- No source changes; only this review document and the README docs-index entry
  were added.
