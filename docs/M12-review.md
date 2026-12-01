# CertCore — Interim Review at M12

| | |
|---|---|
| Reviewed | 2026-12-01 |
| Branch | `docs/paper` @ `7a07157` |
| Base | `main` @ `9ef43ec` (`m11`) |
| Scope | M12.1, M12.2, M12.3, M12.4 and the §14 DoD |
| Verdict | **M12 is not complete, but M12.3 is now complete. M12.1/M12.4 are useful; M12.2 is short; three DoD items fail.** |

## 1. M12 subtasks

| Subtask | Status | Finding |
|---|---|---|
| M12.1 `THEOREMS.md` | **complete as a contract** | T3/T8 are explicitly `todo`; this is honest but fails DoD |
| M12.2 paper draft | **draft only** | ~2,364 words, ~4.7 pages at 500 words/page; target is 8 |
| M12.3 demo script/recording | **complete** | `bench/demo.py`; 1.52 s; transcript in `docs/demo.md` |
| M12.4 README/reproduction | **complete** | clean-clone path tested at `9ef43ec`; see caveats below |

## 2. DoD checklist (§14)

| DoD item | Result |
|---|---|
| `lake build`, zero `sorry` | ✅ |
| `check_sound` only `propext`/`Quot.sound` | ✅ exact gate |
| T1–T6, T8–T10 closed; T7 closed/dropped | ❌ **T3 and T8 todo**; T7 post-month, not “dropped at L2” |
| Haskell certifies ≥ 25/30 benchmarks | ❌ **12 unique programs** certified (31/90 configurations) |
| 10,000 mutations, zero accepts/crashes | ✅ |
| North-star plot + raw CSV | ✅ |
| `TCB.md` one page | ✅ |
| `THEOREMS.md` all statements/status | ✅ table complete, but includes todo rows |
| Demo script ≤3 min from clean clone | ✅ 1.52 s script + transcript |
| 8-page write-up + threats section | ❌ draft ~4.7 pages; threats section exists |

Only **seven of ten** DoD items pass as written.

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

- The reconciliation is accurate: T1/T2/T4/T5/T6/T9/T10 proved; T3/T8 todo;
  T7 post-month.
- The table is a useful artifact, but it exposes that the theorem contract is not
  closed. The paper correctly says T3/T8 are open.
- Do not mark M12.1 “complete” without the DoD qualifier: the *document* is
  complete, the *milestone* is not.

## 5. M12.2 paper draft findings

- Content covers architecture, T5/T6/T9, measurements and threats.
- Length is ~2,364 words / ~16k characters, about **4.7 pages** at 500 words per
  page; the target is 8 pages. It needs substantial expansion or a two-column
  template with figures/tables, not a page-count claim.
- Related work is a generic paragraph; the plan’s Appendix A references are not
  integrated.
- The abstract says “seven contract items proved” — correct — but the body must
  avoid implying T3/T8 are closed.
- The paper says “31 accepts”; it should also say **12 unique programs**, because
  readers will otherwise infer 31/30.
- The paper’s “T1–T6, T8–T10 are in-month” is scope language, not completion.
- The draft is not submission-ready; that is documented in `M12.2.md`.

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

The scratch clean-clone test at `main`/`9ef43ec` passed:

- Lean build/check, Haskell build, suite, axiom, triage, fuzz, plot, frontier,
  failure analysis.
- The new README section and `M12.4.md` are useful.
- The test used the sandbox’s shared `CABAL_DIR`, not a default store; documented.
- macOS/Linux/remote CI and fresh toolchain downloads were not tested.
- The old exhaustive “Reproducing the gates locally” list remains and omits
  `AdversarialDecode`/M11 steps; it should point at the clean-clone section or be
  retired to avoid stale duplication.

## 8. Branch and release state

- `docs/paper` is three commits ahead of `main`.
- M12 has no tag; M11 remains the latest tag.
- Nothing is pushed beyond `m11`.
- M12 should not be merged/tagged as “done” in this state.

## 9. Recommendation

Before M12 can close:

1. **Decide the DoD honestly**:
   - close T3/T8, or amend the DoD to mark them post-month; and
   - either improve analyzer acceptance to ≥25 unique programs, or amend the DoD
     to configuration-level/12-unique and state it in the paper.
2. **Expand the paper** to the target 8 pages and integrate references.
3. **Update README/paper** to distinguish 31 configurations from 12 unique
   programs.
4. Retire or update the stale exhaustive gate list in README.

M12.1, M12.3 and M12.4 can be retained as valid deliverables; M12.2 needs
expansion; the milestone is blocked on the DoD mismatch.
