# CertCore — Interim Review at M6

| | |
|---|---|
| Reviewed | 2026-11-30 |
| Milestone | **M6 — product combinator** |
| Branch / commit | `feat/domain-product` @ `80520cb` (`M6: product combinator and T6`) |
| Build | `lake build` green, 60 jobs |
| Tests | 35/35 (`Product` included) |
| T6 audit | `product_ble_sound`, `product_transfer_sound`, `product_join_sound`: `[propext, Quot.sound]` |
| `Check.lean` diff from `main` | **empty** |
| Merge state | 1 commit ahead of `main` (`c7a70ec`, tagged `m5`); unmerged |
| Verdict | **M6's exit criteria are met.** T6 is proved, `Check.lean` is untouched, and the isolated-precision test passes. The product entailment is deliberately weak (OR), so the pair cannot prove a conjunction from two component facts; that is a precision limitation to document/decide before M9.4. |

This review is based on reading `Product.lean`, `Tests/Product.lean`, the audit
entries, `docs/M6.md`, README/TCB/THEOREMS changes and CI, then building and
running the product test, all 35 Lean tests, and the audit. No source was changed
for this review; only this document and the README docs-index entry are new.

---

## 0. Executive summary

- **The generic combinator is real.** `productDomain (A B : CertDomain)` builds
  the product from two domain *values*, not two hard-coded types.
- **T6 is proved.** `ble_sound`, `transfer_sound`, `join_sound` and the remaining
  `CertDomain` fields are componentwise; the audit is clean.
- **The checker is untouched.** `git diff main -- lean/CertCore/Check.lean` is
  empty. The product is consumed as another `CertDomain`.
- **The isolated-precision test is meaningful.** `Dx` tracks only `x`, `Dy` only
  `y`; the pair proves both assertions and each component alone fails one.
- **The main caveat is entailment precision.** Product `entails` is
  `A.entails a.1 b || B.entails a.2 b`. This is sound but cannot prove a
  conjunction `x == 1 && y == 2` when A knows `x` and B knows `y`. The M6.4 test
  uses two separate assertions, so it passes; a conjunctive program would not.
- **This is not a soundness bug.** T6 is correct; it is a precision/product
  design limitation that matters for M9.4.

**Bottom line.** M6 meets its stated exit and is mergeable. Decide whether to
keep OR entailment and document the limitation, or add a structural conjunction
rule before using the product as the M9 label lift.

---

## 1. What M6 delivers

| Subtask | Delivered |
|---|---|
| M6.1 | `Abs := A.Abs × B.Abs`; componentwise `P`, `gamma`, `ble`, `top`, `transfer`, `join`, `initOf` |
| M6.2 | T6 fields and named theorems; audit clean |
| M6.3 | `productDomain (A B : CertDomain) : CertDomain` |
| M6.4 | `Tests/Product.lean`: pair accepts, each component rejects |

The product definition:

```lean
entails a b := A.entails a.1 b || B.entails a.2 b
```

This is sound: product `gamma` implies each component `gamma`, so either sound
component entailment is sound for the pair.

---

## 2. Strengths

1. **Genericity is executable.** The instance takes two `CertDomain` records; no
   product case was added to the checker.
2. **All fields are proved, not just the three named T6 fields.** `top_sound`,
   `P_step`, `init_sound` and `entails_sound` are present.
3. **The zero-`Check.lean` claim is verified**, not just asserted.
4. **The isolated test exercises both directions.** Each component certificate
   is rejected; the product certificate is accepted.
5. **The audit includes product theorems** and reports only `[propext,
   Quot.sound]`.
6. **The test is in CI** (`Tests/Product.lean` step).

---

## 3. Findings

### M6-F1 (Medium) — product entailment is OR-weak for conjunctions

`Product.productDomain` uses:

```lean
entails a b := A.entails a.1 b || B.entails a.2 b
```

The pair's concretisation is `A.gamma ∧ B.gamma`, so a **structural** product
could prove `x == 1 && y == 2` by combining A's `x` fact with B's `y` fact.
The OR rule cannot:

- A alone cannot entail `x == 1 && y == 2` (does not track `y`);
- B alone cannot entail it (does not track `x`);
- the OR is therefore `false`, even though the pair knows both facts.

M6.4 avoids this by using two separate assertions, each discharged by one
component. That is a valid isolated-precision test, but it does not exercise
conjunctive entailment.

**Recommendation.** Decide before M9.4:

- keep OR and document that the product is a *sound but non-compositional*
  safety test; or
- add a product `entails` rule that handles `and` structurally (and perhaps
  delegates other shapes), with a corresponding `entails_sound` proof.

This is a precision issue, not a T6 soundness issue.

### M6-F2 (Low/Medium) — product has no wire/CLI representation

The product is Lean-only. The certificate `domain` tag is still `interval`;
`certcore check` cannot consume a product certificate. M9.4 is the natural place
to extend the wire format or keep product tests Lean-only.

**Recommendation.** State explicitly that M6 is a kernel-level genericity result;
do not imply the CLI can check product certificates yet.

### M6-F3 (Low) — isolated test uses support-split interval instances

`Dx` and `Dy` are the same interval domain with different supports, not two
different domain theories. This is a legitimate way to show a product over
different tracked facts, but it is weaker than “two genuinely different
domains.” The test still demonstrates that the product can use component facts
that neither component proves alone.

**Recommendation.** Keep the test; label it as a support-split instance, and add
a second, genuinely different component domain later if available.

### M6-F4 (Low) — the product test bypasses the wire format

`Tests/Product.lean` constructs `Certificate D.Abs` directly and calls
`check`; it sets `programHash := ""`. This is appropriate for a kernel-level
test, but it does not prove the decoder/CLI can carry a product certificate.

**Recommendation.** Keep the direct kernel test; add a wire-level product test
only when the format is extended (M9.4).

### M6-F5 (Low) — no M6 merge/tag has been made

The branch is unmerged, which is correct for review. This document is the merge
gate; M6 can be tagged after the entailment decision.

---

## 4. Reproductions

### 4.1 Build and tests

```console
$ lake build
Build completed successfully (60 jobs)
$ lake env lean lean/Tests/Product.lean
$ lake env lean lean/CertCore/Audit.lean
```

### 4.2 Zero checker diff

```console
$ git diff --stat main -- lean/CertCore/Check.lean
(no output)
```

### 4.3 Audit

```text
'CertCore.Product.product_ble_sound' depends on axioms: [propext, Quot.sound]
'CertCore.Product.product_transfer_sound' depends on axioms: [propext, Quot.sound]
'CertCore.Product.product_join_sound' depends on axioms: [propext, Quot.sound]
```

### 4.4 Isolated-precision test

`Tests/Product.lean`:

- `#guard (check DP p certP).isOk`
- `#guard !(check Dx p certX).isOk`
- `#guard !(check Dy p certY).isOk`

All pass.

### 4.5 OR limitation

A conjunctive assertion would be rejected by the product because neither
component alone entails the whole conjunction. This follows directly from the
`||` definition; it is not currently a test, but should be one if OR is kept.

---

## 5. What is not a bug

- **Product `P := A.P ∧ B.P` is sound.** Both invariants must hold.
- **OR entailment is sound.** Product gamma implies each component gamma.
- **The product is allowed to be imprecise.** The checker still verifies the
  certificate; T6 only requires soundness.
- **The support-split test is valid.** It shows component facts that each
  component lacks the other's support for.
- **`Check.lean` being untouched is correct**: a product is a `CertDomain`, not a
  checker rule.

---

## 6. Recommendation

M6’s exit criteria are met. I recommend **merge/tag M6 after one decision**:

1. Keep OR entailing and add a documented “conjunctive product facts are not
   combined” limitation; or
2. Add a structural `and` rule to product `entails` before using the product in
   M9.4.

If option 1 is chosen, merge and tag M6 now; revisiting conjunction can be a
small M9.4 prerequisite. If option 2 is chosen, implement it as an M6.5 fix
before the merge.

---

## 7. Review method

- Read `Product.lean`, `Tests/Product.lean`, `Audit.lean` additions,
  `docs/M6.md`, README/TCB/THEOREMS and CI.
- `lake build` (60 jobs), all 35 tests, product test, audit.
- Verified `Check.lean` is unchanged with `git diff --stat main`.
- No source changes; only this review document and the README docs-index entry
  were added.
