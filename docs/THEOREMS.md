# THEOREMS — the theorem contract

Ten theorems. This file is the contract: a status change here is part of the
commit that closes it. Statements are informal here; the Lean declarations are
authoritative and live in the file named below.

Status values: `todo` · `in-progress` · `proved` · `post-month`.

M12.1 reconciles this table with the actual declarations at tag `m12`
(`a051519`); T3 was added after the `m11` baseline.

| ID | Statement | Role | Difficulty | Status | Milestone | Lean declaration |
|---|---|---|---|---|---|---|
| **T1** | `step_det : step cfg p s = some c₁ → step cfg p s = some c₂ → c₁ = c₂` | Semantics sanity | Low | **proved** | M1.9 | `Semantics.lean:1083` |
| **T2** | `safe_iff` / `safe_iff_exists` / `safe_iff_isSome`: the finite-prefix `Safe` definition, the “no failing run” formulation, and the “some final configuration” formulation agree | Removes coinduction; later proofs are ordinary step inductions | Low | **proved** | M1.10 | `Semantics.lean:1128–1154` |
| **T3** | `run_sound : runEdges cfg n p s = some (edges, q, s') → D.P s → D.gamma a s → D.P s' ∧ D.gamma (transferStar D edges a) s'` (edge-annotated; `CFG.runEdges_run` projects to `run`) | Lifts transfer soundness to traces | Medium | **proved (edge-annotated)** | M3 | `Semantics.lean` (`stepEdge`/`runEdges`/`runEdges_run`), `Proofs.lean` (`run_sound`) |
| **T4** | Per domain: sound `ble`, `join`, `transfer`, `top`, and `entails` | Domain instances; interval instance proved | Medium | **proved (intervals)** | M2 + F1 | `Domain/Interval.lean`, `Domain/IntervalInstance.lean` |
| **T5** | **`check_sound : D.P (State.init p) → check D p c = .ok → Program.safe p`**, where `Program.safe` includes `Program.WF` | **The kernel theorem** | **Medium** | **proved** | M3.7 | `Proofs.lean:691` |
| **T6** | Product instance: `product_ble_sound`, `product_transfer_sound`, `product_join_sound` for `D₁ × D₂` | Combinator (a), genericity made executable | Low | **proved** | M6.2 | `Product.lean:96–113` |
| **T7** | `reduce_sound : γ (ρ (a,b)) ⊆ γ a ∩ γ b` and `reduce_idem : ρ (ρ x) = ρ x` | Reduced product | **High** | **post-month** | M8 | not implemented |
| **T8** | `encode_accepts : IsPostFixpoint p I → InvariantEntailsSafety p I → check D p (encode p I) = .ok` | Usability / two-sidedness of the contract | Medium | **post-month** | M12/post-month | no `encode_accepts`; `CertJson.encode` is only the wire encoder |
| **T9** | `label_sim : stepSharp (s,k) = some (s',k') → step s = some s' ∧ k' = labelAfter …` (+ error iff) | Path sensitivity as a product | Medium | **proved** | M9.3 | `Instrumented.lean:122` |
| **T10** | `decode_sound : decode p s = .ok c → WellFormedCert p c`; `WellFormedCert` includes the M3 structure and `program_hash` binding; malformed input → diagnostic, never a crash | R4 / adversarial input | Low–Medium | **proved** | M4.3 | `CertDecode.lean:381` |

## T4 detail

For the interval instance the declarations are:

- `Interval.ble_sound` — `Domain/Interval.lean:253`;
- `Interval.join_sound` — `Domain/Interval.lean:528`;
- `Interval.top_sound` — `Domain/Interval.lean:592`;
- `bleAbs_sound` — `Domain/IntervalInstance.lean:160`;
- `joinAbs_sound` — `Domain/IntervalInstance.lean:181`;
- `transferAbs_sound` — `Domain/IntervalInstance.lean:609`;
- `entailsAbs_sound` — `Domain/IntervalInstance.lean:1212`;
- `initOf_sound` — `Domain/IntervalInstance.lean:1238`;
- `POn_step` — `Domain/IntervalInstance.lean:1267`.

The product instance supplies T6; the flat label carrier is bookkeeping, not a
safety-proving domain.

## Status reconciliation (M12.1)

- **T3 is proved in an edge-annotated form.** The plan’s `run n` statement cannot
  define `transferStar n`: `run` returns only the final configuration, and
  `step_edge` is existential. `runEdges` records the `EdgeCmd` sequence, and
  `run_sound` proves `P`/`gamma` preservation over it. This is a statement
  revision, not a substitution of `run_inv`.
- **T8 is post-month.** There is no `encode_accepts` or
  `InvariantEntailsSafety` declaration; `CertJson.encode` is a wire encoder, not
  an invariant encoder.
- **T4 is proved for intervals only.** Other domains remain M6/M7 work.
- **T7 is post-month** (M8 reduced product); it is not claimed.
- **T5, T6, T9, T10 are proved** at the declarations listed.
- **T1/T2 are proved**; T1 is determinism of the compiled step machine, and T2’s
  three formulations are the finite-prefix contract.

## Contract notes

- **No theorem ships with `sorry`.** If a lemma must be deferred, it goes in
  [`known-gaps.md`](known-gaps.md) and the branch does not merge.
- **T5’s conclusion is `Program.safe`, which includes `Program.WF`.** A malformed
  source program has no meaning and is never certified safe; the checker
  establishes the decidable source contract first.
- **T4 includes safety entailment.** Safety is not a single `ble` call; each
  domain supplies a sound `entails` test. The interval test is conservative:
  it declines `*`, `/`, array reads and `len` rather than being unsound.
- **Gamma is a predicate, not a `Set`.** The Mathlib-free tree uses
  `Interval.gamma : Interval → I32 → Prop`.
- **T8 is two-sided only with an entailment hypothesis.** The interval
  `ble_complete` half exists; the invariant-encoding half does not.
- **`Program.compile_wf`, `checkWF`, `step_edge` are TCB lemmas, not numbered
  theorems.** They are used by T5 and exercised by `Tests/Compile.lean` and
  `Tests/Edges.lean`.
- **Audit.** `python bench/check_axiom_footprint.py` requires
  `check_sound` exactly `[propext, Quot.sound]`; see [`TCB.md`](TCB.md).
