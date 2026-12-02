# M9 review fixes

This document records what was changed after [`M9-review.md`](M9-review.md).
The backlog for the intentionally deferred work is
[`M9-followups.md`](M9-followups.md).

## F1 — product is not the production path (narrowed, not algorithmically fixed)

The review found that `FlatDomain.product` was production-dead code: the checker
and Haskell analyzer used their own `nextLabel`. Fully connecting the M6 product
to the wire/CLI would be a larger redesign (joint label/state `CertDomain`,
wire encoding, decoder and checker path).

For this fix, the claim was narrowed rather than overstated:

- `M9.4.md` now marks `D × Flat(K)` as a **carrier/bookkeeping instance**, not
  the production checker path;
- `M9.6.md` now calls the demo a **routing/analyzer demonstration**, not a
  production `D × Flat(K)` instantiation;
- C3 is explicitly “routing + demo” until the product/T9/checker bridge is
  designed.

This is a documentation/claim fix. The architectural connection remains open.

## F2 — T9/routing bridge (fixed)

The production routing function is now shared and proved against the T9 label
history.

In `Instrumented.lean`:

```lean
def nextLabel (width : Nat) (c : EdgeCmd) (l : Nat) : Nat

def encodeHistory (width : Nat) : History → Nat
  | [] => 0
  | b :: bs => (2 * encodeHistory width bs + (if b then 1 else 0)) % width
```

The bridge theorems:

- `encodeHistory_labelAfter_branch_true`;
- `encodeHistory_labelAfter_branch_false`;
- `encodeHistory_labelAfter_atomic`.

Each says the finite encoded label after the step is exactly `nextLabel` applied
to the encoded previous history. `Check.lean` imports the shared `nextLabel`
from `Instrumented.lean`; it no longer has a private copy. Tests and the audit
include the bridge; the axioms are `[propext]` or smaller.

This closes the specific “T9 is disconnected from routing” gap for the
branch-history encoding. The Haskell analyzer still has its own copy of the
routing rule (untrusted; covered by the untreated F4 differential gap). It does
**not** make the product production code.

## F3 — FlatDomain semantics (documented)

`FlatDomain` remains `gamma := True`, `transfer := identity` and
`entails := false`. It is a valid carrier/bookkeeping `CertDomain`, not a
semantic label partition. This is now documented in `M9.4.md`; no attempt was
made to pretend it is the C3 mechanism.

## F4 — randomized label-aware differential (open)

Still only one demo, one golden depth harness and one Lean routing regression.
A randomized label-aware differential remains a good next test, but is not
required to fix the T9/routing bridge.

## F5/F6 — demo/init documentation (documented)

`M9.6.md` still records the store/read trick that makes `x` top. `checkInit`
remains entry-label-only; the unreachable-label `bot` rule is documented.

## F7 — repair path (open)

`certcore-repair` still uses the non-label-aware analyzer/emitter. This remains
a future integration item.

## Verification after the fixes

| Check | Result |
|---|---|
| `lake build` | 67 jobs |
| Lean tests | 39/39 |
| Bridge axioms | `[propext]` or smaller |
| `Check.lean` shared `nextLabel` | yes |
| M9.6 demo | depth 0 reject; depth 2 accept |
| Depth bytes | 662 / 971 / 1,511 |
| G2 | 10/10 |
| Differential | 1000/1000 |
