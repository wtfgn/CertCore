# M6 review fixes

This document records the fixes applied after [`M6-review.md`](M6-review.md).

## F1 — product conjunction precision (fixed)

Before, product `entails` was only:

```lean
A.entails a.1 b || B.entails a.2 b
```

That was sound but could not prove `x == 1 && y == 2` when `A` tracks `x` and
`B` tracks `y`. The product now has a structural conjunction rule:

```lean
entails a b :=
  match b with
  | .and l r =>
      (A.entails a.1 l && B.entails a.2 r) ||
      (B.entails a.2 l && A.entails a.1 r) ||
      A.entails a.1 (.and l r) || B.entails a.2 (.and l r)
  | _ => A.entails a.1 b || B.entails a.2 b
```

`entails_sound` now proves:

- if A entails the left conjunct and B the right, product gamma supplies both
  component gammas and strict `evalB` conjunction yields `true`;
- the symmetric cross-component case;
- the original component-entails-the-whole cases.

The new `Tests/Product.lean` guard checks:

```lean
#guard DP.entails (stX 1, stY 2) bBoth
#guard !(Dx.entails (stX 1) bBoth)
#guard !(Dy.entails (stY 2) bBoth)
```

where `bBoth` is `x == 1 && y == 2`.

**`Check.lean` remains unchanged.**

## F2 — product wire format (deferred)

The product is still Lean-only. The certificate domain tag remains `interval`;
a product certificate cannot be decoded/CLI-checked. M9.4 owns this integration.

## F3 — support-split isolated test

The M6.4 test still uses two interval instances with different supports rather
than two distinct domain theories. It demonstrates the product over different
tracked facts; it is documented as a support-split instance.

## F4/F5 — test/merge

The product test remains a direct kernel test with `programHash := ""`; the
wire-level product test is deferred to M9.4. M6 remains unmerged until approval.

## Verification

| Check | Result |
|---|---|
| `lake build` | 60 jobs |
| Lean tests | 35/35 |
| Product isolated test | pair accepts; components reject |
| Product conjunction test | pair entails `x==1 && y==2`; components do not |
| T6 axioms | `[propext, Quot.sound]` |
| `Check.lean` diff from `main` | empty |
