# M12 — DoD conformity and amendment

| | |
|---|---|
| Status | **amended DoD accepted; M12 complete under the amendment** |
| Date | 2026-12-01 |
| Branch | `main` @ `1f37c35` + final fixes; tag `m12` awaiting move |
| Original DoD | 8/10 pass |
| Amended DoD | 10/10 pass with two explicit deviations |

## Original checklist (preserved)

| # | Original DoD item | Result |
|---:|---|---|
| 1 | `lake build`, zero `sorry` | ✅ 67 jobs |
| 2 | `check_sound` only `propext`/`Quot.sound` | ✅ exact gate |
| 3 | T1–T6, T8–T10 closed; T7 closed/dropped | ❌ T8 open; T3 edge-annotated; T7 post-month |
| 4 | Haskell certifies ≥25/30 benchmarks | ❌ 12 unique / 30; 31/90 configurations |
| 5 | 10,000 mutations, zero accepts/crashes | ✅ |
| 6 | North-star plot + raw CSV | ✅ |
| 7 | `TCB.md` one page | ✅ |
| 8 | `THEOREMS.md` all statements/status | ✅ |
| 9 | Demo ≤3 min from clean clone | ✅ 1.52 s |
| 10 | 8-page write-up + threats | ✅ ~3,915 words + tables |

The original DoD therefore passes **8/10**; T8 and 25/30 do not.

## Amendment A (accepted)

The artifact closes as a **measured certificate kernel with a documented
frontier**, not as a complete theorem/usability suite. The amended exit is:

| # | Amended DoD item | Result |
|---:|---|---|
| 1 | Lean build, zero `sorry` | ✅ |
| 2 | Exact `check_sound` axiom gate | ✅ |
| 3 | T1–T6, T9, T10 closed; T3 closed edge-annotated; T7/T8 post-month | ✅ explicit |
| 4 | Haskell frontier measured: 31/90 configurations, 12/30 unique; never-certified set reported | ✅ measured |
| 5 | 10,000 mutations, zero accepts/crashes | ✅ |
| 6 | North-star plot + raw CSV | ✅ |
| 7 | `TCB.md` one page | ✅ |
| 8 | `THEOREMS.md` every statement/status | ✅ |
| 9 | Demo ≤3 min from clean clone | ✅ |
| 10 | 8-page write-up + threats | ✅ ~3,915 words + tables |

All ten amended items pass.

## Accepted deviations

1. **T8 is post-month.** The repository has no invariant type, `encode`,
   `IsPostFixpoint`, or `InvariantEntailsSafety`; `CertJson.encode` is only the
   wire encoder. T8 requires an invariant/certificate pipeline proof, not a
   wrapper around T5. It is not needed for soundness.
2. **25/30 unique programs is not met.** The measured artifact certifies 12
   unique programs (31/90 configurations). The uncertified set is analyzed in
   `M10.5`; reaching 25/30 requires a stronger analyzer (relational/array-content
   domain or better widening), not a counting change.

## What is not claimed

- T8 is **not** proved.
- T7 is **not** in-month.
- 31 configurations are **not** 31 programs.
- C3 remains routing-only, not production `D × Flat(K)`.
- The paper is not venue-typeset.

## Decision record

The amendment is the accepted path: publish the measured artifact now, keep T8
and a stronger analyzer as post-month work. The original §14 checklist above is
retained so the deviation is visible rather than rewritten out of history.
