# CertCore — Interim Review at M9

| | |
|---|---|
| Reviewed | 2026-12-01 |
| Milestone | **M9 — labels / path sensitivity** |
| Branch / commit | `feat/labels` @ `ba22311` (`M9.6: label-aware analysis and depth demo`) |
| Build | `lake build` green, 66 jobs |
| Lean tests | 39/39 |
| Haskell | cabal build green; self-test; G2 10/10; differential 1000/1000 |
| M9.6 demo | depth 0 **reject** at `safety point=5`; depth 2 **accept** |
| Merge state | 7 commits ahead of `main` (`5090793`, tagged `m6`); unmerged |
| Verdict | **M9 works as an engineering demonstration, but its central C3 claim is not yet established.** The checked checker routes labels and the demo is real, but the `D × Flat(K)` product instance and T9's `stepSharp` are not on the production path. Production uses a separate `nextLabel` function and a separate label-aware Haskell worklist. |

This review is based on reading M9.1–M9.6, the instrumented semantics, product
module, checker routing/T5 proof, decoder/emitter changes, Haskell
`analyzeLabeled`, the demo/harnesses and CI, then building and running the
complete M9 gate set. No source was changed for this review; only this document
and the README docs-index entry are new.

---

## 0. Executive summary

- **The demo is genuine.** Depth 0 rejects the program at `safety point=5`;
  depth 2 accepts it. Certificate sizes grow from 662 to 1,511 bytes.
- **The checker routing is real and T5 was repaired.** `nextLabel` routes
  branch edges to successor labels, and the T5 proof carries the current label
  through `run_inv`/`step_progress`.
- **The label-aware analyzer is real.** `analyzeLabeled` keys states by
  `(point,label)`, joins per label, and emits `bot` for unreachable cells.
- **The conceptual C3 path is not closed.** `FlatDomain.product` and
  `stepSharp`/`labelAfter` are used only in tests and audit; production
  `Check.lean` and `Cfg.hs` each reimplement the label transition as
  `nextLabel`. There is no theorem connecting the two.
- **The product is semantically bookkeeping.** `FlatDomain.gamma` is `True`,
  `transfer` is identity, and `entails` is `false`. It cannot represent label
  partitions in the checker.
- **No functional failure was observed** in the tested demo, G2, depth or
  differential gates. The high-severity items are conceptual/architectural,
  not crashes.

**Bottom line.** M9 is mergeable as a functioning label-routing/demo milestone.
Do not describe C3 as “proved via `D × Flat(K)`” yet. Either connect the product
and T9 to the checker path, or explicitly scope the claim to the routing
implementation and demo.

---

## 1. What M9 delivers

| Subtask | Delivered |
|---|---|
| M9.1 | `Flat K` finite carrier; equality `ble`; label enumeration |
| M9.2 | `History`, `labelAfter`, `stepSharp`; branch history updated deterministically |
| M9.3 | T9 `label_sim` iff; projection/lift/error preservation |
| M9.4 | `FlatDomain`, `D × Flat(K)` via M6 product |
| M9.5 | depth 0/1/2 CLI; multi-label certificates; routing |
| M9.6 | label-aware Haskell analysis; depth-0 reject / depth-2 accept demo |

Key checks:

```console
$ python bench/run_m96.py
depth 0: labels=1 bytes=662 reject
depth 1: labels=2 bytes=971 accept
depth 2: labels=4 bytes=1511 accept
```

```console
$ python bench/run_label_depth.py
depth 0: labels=1 bytes=485 accept
depth 1: labels=2 bytes=630 accept
depth 2: labels=4 bytes=900 accept
```

---

## 2. Strengths

1. **T9 is proved at the step level** with a clean iff:
   `stepSharp … = some … ↔ step … = some … ∧ k' = labelAfter …`.
2. **T5 was genuinely adapted**, not bypassed: routing changed the edge
   obligation, and `run_inv`/`step_progress` now carry a label and its bound.
3. **The demo exercises real precision.** The branch states are distinct at the
   assertion, and depth 0 actually fails on the same program.
4. **Label-aware analysis is per-label.** It does not merely duplicate states.
5. **The checker enforces power-of-two label counts**, and the decoder accepts
   the `branch-history` scheme.
6. **The regression for routing is direct.** `Tests/LabelRouting.lean` makes
   the same-label target fail and the routed target accept.
7. **The public gate set remains green**, including G2, the differential and
   the audit.

---

## 3. Findings

### M9-F1 (High) — the `D × Flat(K)` product is not the production label path

Evidence:

- `FlatDomain.product` is used only in `Tests/LabelProduct.lean` and the audit;
- `Product.productDomain` is used only in product tests/audit;
- `Check.lean` uses its own `nextLabel` (`nextLabel width e.cmd l`);
- `Cfg.hs` has a separate `analyzeLabeled` and a separate `nextLabel`;
- the M9.6 demo never constructs a `FlatDomain.product`.

So the implementation demonstrates **label routing**, not that path sensitivity
is an instance of the M6 product. The C3 sentence in the plan (“path sensitivity
is derivable as `D × Flat(K)`”) is not established by the current production
path.

**Recommendation.** Either:
- make the checker/analyzer route through a product/labelled `CertDomain` whose
  label component is the one used by the certificate; or
- narrow the milestone write-up to “routing implementation + demo” and mark the
  product instantiation as illustrative, not the proven mechanism.

### M9-F2 (High/Medium) — T9 is disconnected from the actual routing rule

`label_sim` is about:

```lean
History := List Bool
labelAfter (cfg) p s k = true/false :: k
```

Production routing is:

```lean
nextLabel width e.cmd l = (2*l + bit) % width
```

There is no theorem that:

- a finite label `l` encodes the corresponding `History`;
- `nextLabel` is the encoded form of `labelAfter`;
- truncation to depth `d` preserves the partition/invariant.

T5 remains sound because it treats `nextLabel` as an arbitrary deterministic
function; that does **not** establish label adequacy or the C3 simulation story.
T9 and the checker are two correct but separate developments.

**Recommendation.** Define `encodeHistory : List Bool → Fin (2^d)` and prove
`encodeHistory (labelAfter …) = nextLabel …`, or use a label domain whose
transition is the one T9 describes. Without that bridge, T9 cannot support the
C3 claim.

### M9-F3 (Medium) — `FlatDomain` is semantically trivial

`LabelProduct.lean` defines:

```lean
gamma _ _ := True
transfer _ a := a
entails _ _ := false
```

That is a valid `CertDomain`, but it is bookkeeping. It does not constrain the
concrete state by the label, and its transfer does not follow the branch. The
product is therefore not a semantic label product; M9.4’s name overstates it.

**Recommendation.** If the product is meant to be the C3 mechanism, give the
label component a real transition (and likely a joint `gamma`/`P` contract).
Otherwise document it as a carrier instance used for T6/type plumbing.

### M9-F4 (Medium) — single demo, no label-aware differential

The label-aware Haskell analyzer and Lean `nextLabel` are separately written
mirrors. Coverage is:

- one M9.6 branch demo;
- one golden depth harness;
- one Lean routing regression.

There is no randomized differential over branchy programs at depths 0/1/2, so a
routing mismatch between Haskell and Lean would only appear when someone writes
a matching fixture.

**Recommendation.** Add a label-aware differential: generate branchy programs,
run Haskell `--depth 0/1/2`, check with Lean, and compare accept/reject plus
per-label cell contents. Include at least one depth-0 reject / depth-2 accept
case beyond the demo.

### M9-F5 (Low/Medium) — the demo creates `top` via store/read

`m96-demo.imp` uses:

```text
array a[1]; a[0] := 0; x := a[0]; ...
```

The store makes the memory cell top, then the read makes `x` top, so both
branches are reachable. This is a valid over-approximation but an artificial
way to obtain nondeterminism; a reader may confuse it with a true input.
**Recommendation.** Keep the fixture, but explain in `M9.6.md` why the
store/read is needed (no input command in the language) and consider a clearer
top-producing construct later.

### M9-F6 (Low) — `checkInit` now checks only the entry label

This is necessary so unreachable labels can be `bot`, and T5 was updated. It is
sound, but the label-reachability contract is implicit: missing cells are top,
explicit `bot` skips, and only the entry label must contain the initial state.
**Recommendation.** Document this rule in `certificate-v1.md`/`M9.6.md` and add
a small test for an entry label with `bot` plus a reachable label 0.

### M9-F7 (Low) — repair remains non-label-aware

`certcore-repair` still uses `analyze`/`emitCertificate`, not
`analyzeLabeled`/`emitCertificateLabeled`. A depth flag cannot be used through
the repair path today. This is outside M9.6’s demo but a future integration
point.

### M9-F8 (Low) — depth-0 golden growth is not evidence of partitions

The M9.5 golden program has no branch, so its 1/2/4-label growth is structural,
not precision. M9.6 supplies the actual branch demo; keep that distinction
explicit.

### M9-F9 (Low) — no M9 review/merge/tag has been made

The branch is unmerged; this review is the gate. Merge/tag should wait for a
decision on F1/F2.

---

## 4. Reproductions

### 4.1 Demo

```console
$ python bench/run_m96.py
depth 0: labels=1 bytes=662 reject
depth 1: labels=2 bytes=971 accept
depth 2: labels=4 bytes=1511 accept
```

Depth 0 diagnostic: `reject: safety point=5`.

### 4.2 Production path does not use the product

```console
$ rg -n "FlatDomain|productDomain" lean/CertCore/Check.lean \
    lean/CertCore/Proofs.lean haskell/app haskell/src
(no matches)
```

`FlatDomain.product` appears only under `lean/Tests` and docs/audit.

### 4.3 T9 and routing are separate

```console
$ rg -n "stepSharp|labelAfter" lean/CertCore/Check.lean lean/CertCore/Proofs.lean
(no matches)
```

`nextLabel` appears in `Check.lean` and `Cfg.hs`; T9 uses `labelAfter` on
`History`.

### 4.4 Full gates

```console
$ lake build
Build completed successfully (66 jobs)
$ lake env lean lean/CertCore/Audit.lean
...
$ cabal --builddir=dist-m9review run certcore-ast-check --offline -- --selftest
typed: ok; transfer: ok; cfg: ok; widen: ok
$ python bench/run_g2.py
ok: 10 G2 programs accepted end-to-end
$ python bench/diff_transfer.py --count 1000 --seed 2027
ok: 1000 random transfer cases matched
```

### 4.5 T5 audit

`check_sound`, `label_sim`, `FlatDomain.domain`/`product` and the decoder all
report `[propext, Quot.sound]`.

---

## 5. What is not a bug

- **T5 is sound with arbitrary deterministic routing.** The checker checks every
  source label and the selected target label; labels need not be semantically
  meaningful for safety.
- **T9 is a correct theorem for its own `History`/`labelAfter` semantics.**
- **`FlatDomain` is a valid `CertDomain`**, even though it is semantically
  trivial.
- **The demo’s depth-0 rejection is a real safety rejection**, not a malformed
  certificate.
- **The label-aware emitter’s bot cells are intentional**: unreachable labels
  must be skipped by safety/edges, and init is entry-label-only.
- **The local cabal build-directory workaround** is a sandbox artifact, not a
  product requirement.

---

## 6. Recommendation

M9’s **engineering exit criteria** are met: T9 closes, the demo exists, and byte
counts are recorded. I recommend **not merging/tagging M9 as the C3 proof yet**.
Before merge:

1. Decide F1/F2:
   - connect `nextLabel` to `labelAfter`/T9 with a finite encoding and
     truncation proof; and
   - either use the `FlatDomain.product` path in the checker/analyzer or rename
     the M9.4 claim to a carrier/bookkeeping instance.
2. Add the label-aware random differential (F4).
3. Document the demo’s top-producing store/read (F5) and the entry-label init
   rule (F6).
4. If the above is deferred, merge M9 as a **routing/demo** milestone and amend
   the C3 wording in the plan/review.

---

## 7. Review method

- Read M9.1–M9.6 source, docs, Haskell `analyzeLabeled`, Lean
  `Instrumented`/`LabelProduct`/`Check`/`Proofs`, decoder/emitter and CI.
- `lake build` (66 jobs), 39 Lean tests, audit, Haskell build/self-test, G2,
  depth harness, M9.6 harness and 1000-case differential.
- Traced production uses of `FlatDomain`, `Product.productDomain`, `stepSharp`,
  `labelAfter` and `nextLabel` with `rg`.
- No source changes; only this review document and the README docs-index entry
  were added.
