# CertCore — Final project review

| | |
|---|---|
| Reviewed | 2026-12-02 |
| Commit | `main` @ `1f37c35`; tag `m12` @ `2110292` |
| Scope | whole project, release readiness |
| Mechanical gates | ✅ build/tests/audit/fuzz/suite/frontier/demo/G2/clean clone |
| Verdict | **Code and clean-clone reproduction are release-ready. Documentation and tag alignment are not.** |

## 1. Mechanical evidence

| Check | Result |
|---|---|
| `git status` | ✅ clean |
| `lake build` | ✅ 67 jobs |
| Lean tests | ✅ 40/40 |
| `sorry` grep | ✅ no matches |
| `run_sound` axioms | ✅ `[propext, Quot.sound]` |
| `check_sound` axiom gate | ✅ exact |
| Suite | ✅ 30 programs / 5 families / 22 safe / 8 unsafe |
| Mutation fuzz | ✅ 10,000 / 0 accepts / 0 crashes |
| Triage | ✅ 0 regression entries |
| Frontier | ✅ 90 rows / 31 accepts / 0 soundness violations |
| Failure analysis | ✅ 35 rejected-safe / 10 never-certified |
| G2 | ✅ 10/10 |
| Clean clone at `1f37c35` | ✅ Lean+Haskell build, suite, axiom, triage, fuzz, plot, frontier, G2, demo |
| Demo | ✅ 1.75 s in the clean clone |

No code blocker found.

## 2. Findings

### R1 — `known-gaps.md` is stale and contradicts M9/M12 (high)

`docs/known-gaps.md` still says:

- “M3 is flat-label only; multi-label certificates rejected until M9.3”;
- “T8’s generic inclusion half is a pending M4 contract decision”;
- no final T7/T8/12-of-30 limitation rows.

M9 exists, T3 is proved, T8 is post-month, and the final frontier is 12/30 unique.
The trusted-tree gap page must be rewritten for the release; it currently
misstates the project’s own scope.

### R2 — `m12` tag does not include the final review commit (high)

- `main` / `origin/main` = `1f37c35`.
- tag `m12` = `2110292` (before “finalize M12 review”).

A release tag should point at the final reviewed commit, or the final review
should be explicitly untagged. Decide before release.

### R3 — stale M12 labels/counts (medium)

- `README.md` calls `M12-review` “DoD not met” and `M12-DoD` “blockers”; both
  should say amended DoD accepted.
- `M12.2.md` still says “T3 and T8 are stated as open” and 3,874 words.
- `M12.4.md` still says “T3/T8 gaps ... unchanged”.
- `M12-review.md` still says ~3,874 words / ~7.7 pages in one place.

These contradict `THEOREMS.md`, `M12-DoD.md`, and the final paper.

### R4 — README exhaustive gate list is stale (medium)

The “Reproducing the gates locally” list:

- omits `AdversarialDecode.lean` and M11 steps;
- uses Unix-only `/tmp` and `grep` commands;
- duplicates the tested clean-clone section.

Replace it with a pointer to `M12.4.md` plus the key gate commands, or retire it.

### R5 — TCB does not mention `runEdges`/`run_sound` (medium)

`TCB.md` covers `isBot`, `check-batch`, `Semantics`, and `Proofs`, but does not
call out the T3 trusted additions (`stepEdge`, `runEdges`, `run_sound`). The
generic rows are not false, but the final TCB should name the new trusted
executable trace path.

### R6 — Paper is not venue-formatted (low, post-release)

The draft is ~3,915 words plus tables; the 8-page target is an estimate, not a
typeset result. References [10]/[11] are terse. This is documented and is not a
release blocker for the artifact.

### R7 — Fuzzer/timing caveats (accepted)

8,400/10,000 mutations are malformed; timings are single-run. Both are documented
in M10/M11 and must stay in the release note.

## 3. What is solid

- T5 `check_sound` and T3 `run_sound` are proved and audited.
- T3 is correctly described as edge-annotated; no claim of the literal `run n`
  statement.
- Decoder has 12 adversarial cases and a 10,000-case fuzz path.
- The clean-clone test at the final commit passes all gates.
- 31/90 configurations vs 12/30 unique is correctly distinguished in the paper,
  DoD and review (except stale M12 labels).
- C3 is documented as routing-only.

## 4. Resolution after the review pass

| Finding | Resolution |
|---|---|
| R1 `known-gaps.md` stale | ✅ rewritten for final T3/T7/T8/12-30 state |
| R2 tag/main mismatch | ⏳ pending final tag decision |
| R3 stale M12 labels/counts | ✅ README/M12.2/M12.4/M12-review corrected |
| R4 stale README gate list | ✅ relabelled historical, points to M12.4 |
| R5 TCB missing T3 | ✅ `stepEdge`/`runEdges`/`run_sound` added |
| R6 paper formatting | accepted post-release |
| R7 fuzzer/timing caveats | accepted and documented |

The clean clone at `1f37c35` passed Lean/Haskell build, suite, axiom, triage,
fuzz, plot, frontier, G2 and the demo (1.75 s).

## 5. Release blockers and order

1. Rewrite `known-gaps.md` for the final T7/T8/12-30 state. ✅
2. Fix M12 labels/counts in README, M12.2, M12.4, M12-review. ✅
3. Add T3/`runEdges` to TCB. ✅
4. Replace/retire the stale README gate list. ✅
5. Move `m12` to the final commit (or add `m12-final`). ⏳
6. Publish a release note with the amended DoD and caveats.

## 6. Verdict

**Code and clean-clone reproduction are release-ready. Documentation blockers
are fixed; only the final tag decision and release note remain.** After moving
the tag, freeze the project.

No T8/analyzer/venue work is required for this release.

## 7. Independent reviewer reconciliation

The independent reviewer independently found the same release blockers. Status
after fixes:

| Independent finding | Resolution |
|---|---|
| `m12`/main mismatch | ⏳ move tag after this commit |
| clean clone tested pre-T3 | ✅ re-tested `1f37c35` (Lean/Haskell/suite/axiom/triage/fuzz/frontier/G2/demo) |
| TCB lacks T3 | ✅ `stepEdge`/`runEdges`/`runEdges_run`/`run_sound` added |
| T3 lacks projection to `run` | ✅ `CFG.runEdges_run` proved and audited |
| T8 todo vs post-month contradiction | ✅ T8 is post-month everywhere |
| Paper says m11 / T8 in-month | ✅ updated to m12 and T8 post-month |
| T5 line `Proofs.lean:661` | ✅ updated to `:691` |
| `known-gaps.md` false flat-label/T8-M4 claims | ✅ rewritten |
| README gate list incomplete | ✅ relabelled historical, points to M12.4 |
| CI cabal mismatch / no run_sound gate / no demo | ✅ docs aligned; run_sound/runEdges_run gate; demo CI step |
| Commands overwrite tracked results | ✅ documented in M12.4 |
| Word counts stale | ✅ 3,915 words |
| `Check.lean` bot comment stale | ✅ corrected |

Only the tag move/release note remains.
