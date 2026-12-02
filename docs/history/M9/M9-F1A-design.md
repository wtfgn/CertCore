# M9-F1A design — production `D × Flat(K)` vs. routing-only C3

| | |
|---|---|
| Status | **design decision: Option B (routing-only) recommended** |
| Date | 2026-12-01 |
| Predecessor | F4A label differential; `m9` tag |
| Applies to | C3 wording, M9.4/M9.6, M10 planning |
| Code impact | none in this spike |

## 1. The gap

Today:

- `CertDomain` is over the ordinary `State` only;
- the certificate stores `(point,label) ↦ Abs`;
- the checker loops labels and routes an edge to `nextLabel …`;
- `FlatDomain.product` is a T6 instance but is not used by `Check.lean`;
- T9 `stepSharp`/`labelAfter` is a separate instrumented semantics on
  `History := List Bool`; the finite bridge (`encodeHistory`) is proved for
  `nextLabel`, but the checker itself still operates on ordinary `State`.

This is why M9 is honest only as **routing + demo** unless the checker is moved
to an instrumented state.

## 2. Option A — put the product on the production path

To make `D × Flat(K)` the checker domain, the kernel must reason about a
**concrete state plus label**, not ordinary `State`. Two variants:

### A1 — generalize `CertDomain` over the concrete state type

Sketch:

```lean
structure CertDomain (S : Type) where
  P : S → Prop
  Abs : Type
  gamma : Abs → S → Prop
  ...
```

- instantiate `S := State × Label` for the labelled product;
- lift `EdgeCmd.exec` to `State × Label` (use T9's `labelAfter`);
- state the checker/T5 theorem over the instrumented step;
- project through T9 to ordinary safety for the final result;
- product `D × Flat(K)` becomes a real `CertDomain (State × Label)`;
- certificate wire needs a labelled-domain kind (or an explicit label binder).

This is the faithful C3 construction.

### A2 — keep `CertDomain` over `State`, add an external label projection

A checker could carry a trusted `labelOf : Abs → Label` and route using it.
That avoids generalizing the state type, but the product's `gamma` still does
not see the label; it is another side-channel, not C3.

### Cost/risk of A

- changes the central `CertDomain`/T5 interfaces;
- changes every instance (`interval`, product, label domain);
- changes the checker theorem and potentially the certificate wire/decoder;
- requires a product-specific analyzer/emitter path;
- probably reopens M4/M5/M6 proofs and fixtures;
- delays M10 and the measured north-star work.

This is research/architecture work, not a small M9 patch.

## 3. Option B — C3 narrowed to routing + demo

Keep:

- T5 over ordinary `State`;
- labels as certificate indices;
- a trusted deterministic `nextLabel` (shared by `Check.lean` and the bridge);
- T9 as a separate instrumented-semantics theorem;
- `FlatDomain`/product as a **carrier/bookkeeping** `CertDomain` for T6/type
  illustration, not the production checker.

Claim C3 as:

> Finite branch-history labelling + trusted routing buys path sensitivity in the
> analyzed demo, without a new certificate theory. The `D × Flat(K)` product is a
> type-level carrier; making it the production checker is deferred (F1A-A).

This is the current honest state and the recommended scope for now.

## 4. Decision matrix

| Criterion | A1 (product on path) | A2 (external label) | B (routing-only) |
|---|---|---|---|
| Faithful C3 `D × Flat` | yes | no | no |
| Kernel/T5 rework | large | medium | none |
| Wire change | likely | likely | none |
| M10 schedule | delayed | delayed | preserved |
| Demo already works | yes | yes | yes |
| Honors review | yes | partial | yes, narrowed |

**Decision: B now.** A1 is deferred as a separate research milestone if the
write-up needs C3 as a product theorem.

## 5. What to change for B

- keep the M9.4 carrier wording (done);
- keep README “C3 narrowed” (done);
- keep M9.6 “routing/analyzer demonstration” (done);
- mark F1A as **closed by scope** in `M9-followups.md`;
- update the plan’s C3 row with a note that M9 does not establish production
  `D × Flat(K)`;
- do not claim the product is production code in any future paper text.

## 6. What would reopen F1A-A

Reopen only if:

- the paper/thesis needs C3 as a product-instantiation theorem; or
- M10 measurements need the product path to be semantically meaningful; or
- a reviewer requires the product to be more than a carrier.

The F1A-A acceptance criteria remain in `M9-followups.md` (Option A section).

## 7. Consequence for M10

M10 may use the **routing** implementation for the label-depth axis. Label-depth
results must be described as routing depth, not as a product instantiation.
F4A already covers the routing/analyzer differential for one/two branch points.
