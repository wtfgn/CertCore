# CertCore — M12 Review (final)

| | |
|---|---|
| Reviewed | 2026-12-02 (final post-merge pass) |
| Branch | `main` @ `1f37c35` + final fixes; tag `m12` awaiting move |
| Base | `m11` @ `9ef43ec` |
| Scope | M12.1, M12.2, M12.3, M12.4 and the §14 DoD |
| Verdict | **M12 is complete under the accepted amended DoD.** Original DoD: 8/10; amended DoD: 10/10 with T8 and 25/30 as explicit deviations. |

## 1. M12 subtasks

| Subtask | Status | Finding |
|---|---|---|
| M12.1 `THEOREMS.md` | **complete as a contract** | T3 proved edge-annotated; T8 post-month; fails original DoD only on T8 |
| M12.2 paper draft | **expanded draft** | ~3,915 words / ~7.8 pages + tables; 13 references; venue formatting not checked |
| M12.3 demo script/recording | **complete** | `bench/demo.py`; 1.52 s; transcript in `docs/demo.md` |
| M12.4 README/reproduction | **complete** | clean-clone path tested at `1f37c35`; see caveats below |

## 2. DoD checklist (§14)

| DoD item | Result |
|---|---|
| `lake build`, zero `sorry` | ✅ |
| `check_sound` only `propext`/`Quot.sound` | ✅ exact gate |
| T1–T6, T8–T10 closed; T7 closed/dropped | ❌ **T8 post-month (original DoD)**; T3 proved edge-annotated; T7 post-month |
| Haskell certifies ≥ 25/30 benchmarks | ❌ **12 unique programs** certified (31/90 configurations) |
| 10,000 mutations, zero accepts/crashes | ✅ |
| North-star plot + raw CSV | ✅ |
| `TCB.md` one page | ✅ |
| `THEOREMS.md` all statements/status | ✅ table complete, but includes todo rows |
| 8-page write-up + threats section | ✅ expanded draft ~7.8 pages + tables; threats included |
| Demo script ≤3 min from clean clone | ✅ 1.52 s script + transcript |

Only **eight of ten** original DoD items pass as written. The accepted amendment
(see [`M12-DoD.md`](M12-DoD.md)) records T8 post-month and 31/90 configurations /
12 unique programs; under that amended table all ten items pass.

## 3. Certified-program count

`bench/results/frontier.csv` has 31 accepts across 90 configurations, but they
cover only:

```text
abs, arith-add, arith-sub, array-len, array-loop, const-assert,
div-ok, if-bot-arm, if-one, if-same-value, if-two-demo, max
```

That is **12 unique programs out of 30**, not ≥25. The 31 number is correct as a
configuration count and is what the paper reports, but it cannot satisfy the DoD
line as written. This distinction must be explicit in the paper and README.

## 4. M12.1 findings

- The reconciliation is accurate: T1/T2/T3(edge-annotated)/T4/T5/T6/T9/T10
  proved; T8 post-month; T7 post-month.
- The table is a useful artifact, but it exposes that the theorem contract is not
  fully closed. The paper correctly says T8 is post-month and T3 uses a revised
  statement.
- Do not mark M12.1 “complete” without the DoD qualifier: the *document* is
  complete, the *milestone* is not.

## 5. M12.2 paper draft findings

- Content covers architecture, T5/T6/T9, measurements and threats.
- Length is now ~3,915 words / ~7.8 pages plus tables and code; this meets the
  8-page target as an estimate. Venue formatting is still unchecked.
- Related work now integrates 13 references from the plan's Appendix A.
- The draft adds the **12 unique programs** table; it no longer leaves readers to
  infer 31/30.
- The abstract says “eight contract items proved” — correct — and T8 is
  explicitly open; T3 is stated in its edge-annotated form.
- The paper’s “T1–T6, T8–T10 are in-month” is scope language, not completion.
- The draft is not submission-ready; venue formatting and independent reading
  remain.

## 6. M12.3 demo

Now complete.

`bench/demo.py` is deterministic and runs in **1.52 s**:

1. emits the golden AST and analyzer certificate (485 bytes);
2. checks and prints `accept`;
3. changes `x` at point 1 from 4 to 5 and prints
   `reject: edge point=0 label=0`;
4. prints the `check_sound` audit line;
5. prints the frontier summary (31/90 configs; 12 unique programs).

The text transcript is `docs/demo.md`. No video/asciinema is required; the script
is the reproducible recording.

## 7. M12.4 reproduction

The clean-clone test at `main`/`1f37c35` passed:

- Lean build/check, Haskell build, suite, axiom, triage, fuzz, plot, frontier,
  failure analysis.
- The new README section and `M12.4.md` are useful.
- The test used the sandbox’s shared `CABAL_DIR`, not a default store; documented.
- macOS/Linux/remote CI and fresh toolchain downloads were not tested.
- The old exhaustive “Reproducing the gates locally” list remains and omits
  `AdversarialDecode`/M11 steps; it should point at the clean-clone section or be
  retired to avoid stale duplication.

## 8. Branch and release state

Final state:

- `main` / `origin/main` = `2110292`;
- annotated tag `m12` pushed, pointing at `2110292`;
- `docs/paper` fast-forwarded into `main`;
- worktree clean.

M12 is merged/tagged under the amended DoD.

## 9. Recommendation

M12 closes under the amended DoD. Remaining post-month work:

1. **T8** — invariant encoder and `encode_accepts`.
2. **Analyzer precision** — relational/array-content push toward 25/30 unique.
3. **Paper** — venue template, reference style and independent read.
4. Retire or update the stale exhaustive gate list in README.

M12.1, M12.2, M12.3 and M12.4 are substantive deliverables. The tag records the
amendment text, not an unqualified original-DoD pass.
See [`M12-DoD.md`](M12-DoD.md) for the explicit amendment/T8 decision.

## 10. Final post-merge verification

| Check | Result |
|---|---|
| `lake build` | ✅ 67 jobs |
| Lean tests | ✅ 40/40 |
| `run_sound` axioms | ✅ `[propext, Quot.sound]` |
| `check_sound` axiom gate | ✅ exact |
| Mutation fuzz | ✅ 0 accepts / 0 crashes |
| Demo | ✅ 1.52 s |
| Remote `main` / `m12` | ✅ pushed |
| Worktree | ✅ clean |

The original DoD remains 8/10; the amended DoD is 10/10 with T8 and 25/30
explicitly deferred. No unqualified “original DoD passed” claim is made.
