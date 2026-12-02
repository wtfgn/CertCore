# M9 follow-ups — path-sensitivity work after `m9`

| | |
|---|---|
| Status | **open backlog** |
| Tag | `m9` = `4d120a2` |
| Base | `main` @ `4d120a2` |
| Purpose | Record the work deliberately excluded from the narrowed M9 merge |
| Rule | Do **not** claim C3 is proved by `D × Flat(K)` until F1 is closed |

M9 merged as a **routing/demo** milestone. The label-aware demo and the
T9/finite-routing bridge are real; the M6 product is not the production checker
path. This document turns the review findings into concrete follow-up work.

---

## 1. Backlog

| ID | Finding | Priority | Work | Blocking? |
|---|---|---|---|---|
| **M9-F1A** | M9-F1/F3 | High | **Decision: B — C3 narrowed; A (production product) deferred** — see [`M9-F1A-design.md`](M9-F1A-design.md) | Paper claim only |
| **M9-F4A** | M9-F4 | Medium | Randomized/template label-aware differential (Haskell vs Lean, depths 0/1/2) — **implemented** | No |
| **M9-F7A** | M9-F7 | Low | Label-aware repair (`certcore-repair --depth`) — **implemented** | No |
| **M9-F6A** | M9-F6 | Low | Entry-label/`bot`/reachability contract tests and docs — **implemented** | No |
| **M9-F5A** | M9-F5 | Low | Clarify/clean the demo’s top-producing input path — **implemented (documented)** | No |

Recommended order: **F4A → F1A spike → F1A implementation (if adopted) → F7A → F6A/F5A**.
F4A is cheap and catches divergence while F1A is designed.

---

## 2. M9-F1A — make the labelled product real (or close the claim)

**Decision (2026-12-01): Option B, routing-only C3.** The design spike is in
[`M9-F1A-design.md`](M9-F1A-design.md). Production `D × Flat(K)` (Option A1) is
a separate research milestone; M10 may use routing but must not claim a product
instantiation.

### Problem

Production routing is a standalone function:

```lean
nextLabel (width : Nat) (c : EdgeCmd) (l : Nat) : Nat
```

`FlatDomain.product` / `Product.productDomain` are used only by tests/audit.
The product’s flat component has `gamma := True`, `transfer := identity`, and
`entails := false`, so it is a carrier, not a semantic label partition.

### Option A — integrate the product (preferred if C3 remains primary)

Required design work:

1. Give the flat label component a real transition:
   - either `transfer` computes the encoded branch history; or
   - expose a `nextLabel`/`labelOf` projection through the labelled `CertDomain`.
2. Connect the checker:
   - target cell is selected from the transferred label, not a side-channel
     `nextLabel`;
   - `checkInit`/entry-label/bot rules remain sound;
   - T5 proof is reworked once, generically.
3. Connect the emitter/decoder:
   - a certificate’s domain kind identifies the labelled product;
   - labels remain finite and power-of-two;
   - Haskell emits the product states, not duplicate/bot bookkeeping.
4. Keep `FlatDomain` honest: define what `gamma (d,l) s` means. If the label is a
   history annotation, state the joint invariant explicitly and prove the
   abstraction relation.
5. Add a product-specific path demo; the existing M9.6 demo may remain as a
   routing regression.

Acceptance:

- production checker constructs the labelled product (grep `Product.productDomain`
  outside tests is nonempty);
- no private routing function in Haskell; it follows a documented product
  transition;
- T5/T9 bridge closes for the production transition;
- `Check.lean` has one generic routing path, not a product special case;
- the M9.6 demo still passes at depth 0/2;
- tests/audit/G2/differential remain green.

Branch suggestion: `feat/labelled-product`.

Risk: this is architecture work, not a patch; it may change the certificate wire
domain descriptor and decoder. Do a design spike before committing to it.

### Option B — permanently narrow C3

If the product is not going to be production code:

- keep `FlatDomain` explicitly as a carrier/bookkeeping `CertDomain`;
- remove “C3 proved by `D × Flat(K)`” from plan/thesis wording;
- state C3 as “routing implementation + demo”, with the product as a type-level
  illustration;
- add a short note to `docs/THEOREMS.md`/README so the distinction cannot drift.

Acceptance: no document claims production `D × Flat(K)`; reviews link to this
follow-up.

---

## 3. M9-F4A — label-aware differential (implemented)

Implemented in [`M9-F4A.md`](M9-F4A.md): `bench/diff_labels.py` runs one- and
two-branch templates at depths 0/1/2 and requires the expected accept/reject
verdicts. Current run: 50 cases, seed 2026. The broader randomized-IMP work
below remains a useful extension.

### Problem

Haskell `analyzeLabeled`/`nextLabel` and Lean `nextLabel` are separate mirrors.
Coverage is one demo, one golden depth harness and one routing regression.

### Work

Add `bench/diff_labels.py`:

- generate branchy programs (if/else, nested branches, loops with guards);
- run Haskell `certcore-analyze --depth 0|1|2`;
- run `lake exe certcore check`;
- compare:
  - accept/reject verdict;
  - diagnostic kind/point/label;
  - certificate label count and cell presence (optional semantic normalization);
- deterministic seed and case dump under `scratch/`;
- at least 500 cases; CI step in the combined G2 job.

Suggested first corpus:

- branch with both arms reachable;
- branch where one arm is infeasible (bot refinement);
- merge point with distinct path states;
- nested branch (depth 2);
- assert conjunction/disjunction;
- division/array edge cases under labels.

Acceptance:

- zero divergences over recorded seed/count;
- at least one depth-0 reject / depth-2 accept generated case beyond the manual
  demo;
- CI runs it.

Branch suggestion: `bench/label-differential`.

---

## 4. M9-F7A — label-aware repair (implemented)

See [`M9-F7A.md`](M9-F7A.md); `bench/run_repair_depth.py` covers depths 0/2.

### Problem

`certcore-repair` still calls `analyze`/`emitCertificate` (duplicate label 0),
not `analyzeLabeled`/`emitCertificateLabeled`. It has no `--depth`.

### Work

- add `--depth 0|1|2` to `certcore-repair`;
- use the label-aware analyzer/emitter;
- parse the diagnostic `label=`;
- reduced-precision fallback should drop the affected label/point, not all labels;
- test:
  - a depth-aware acceptance path;
  - a second-rejection path;
  - an unreachable-label bot case.

Acceptance:

- repair works from `haskell/` and repo root;
- depth flag propagates to analyzer/checker;
- M5.6 repair fixtures still pass at depth 0.

---

## 5. M9-F6A — entry label / bot / reachability contract (implemented)

See [`M9-F6A.md`](M9-F6A.md); `LabelRouting.lean` pins the explicit-bot entry
label case and the rule is in `certificate-v1.md` §3.1.

### Problem

`checkInit` checks only `cert.entry.label`; other labels may be explicit `bot`.
This is sound but only documented in M9.6 prose.

### Work

- add a short section to `certificate-v1.md` on label reachability:
  - entry label init;
  - absent cell = top;
  - explicit bot = unreachable label;
  - edges from bot source skipped;
- add tests:
  - entry label 0, label 1 bot, reachable label 0;
  - bot at a source label and an edge to another label;
  - no safety obligation for bot labels.

Acceptance: tests pin all three cases; docs match checker behavior.

---

## 6. M9-F5A — demo input clarity (implemented as documentation)

### Problem

The demo uses `array a[1]; a[0] := 0; x := a[0]` to obtain a top value because
IMP has no input command. This is valid but artificial.

### Work

- document the top-producing trick next to the demo (M9.6 already notes it);
- optionally add a small `input`/nondet primitive later, but that is a language
  change outside M9;
- keep the current fixture as a regression.

Acceptance: a reader can explain why both branches are reachable without
mistaking the store/read for real input.

---

## 7. Commands and gates

Every follow-up should keep these green:

```console
$ lake build
$ python bench/run_m96.py
$ python bench/run_label_depth.py
$ python bench/run_g2.py
$ python bench/diff_transfer.py --count 1000 --seed 2027
$ lake env lean lean/CertCore/Audit.lean
```

New follow-ups should add their own deterministic harness/CSV and CI step rather
than relying on manual runs.

---

## 8. What is deliberately not being done

- No claim that `D × Flat(K)` is the production checker path until F1A-A.
- No label-aware randomized differential yet (F4A).
- No label-aware repair yet (F7A).
- No new input/nondet language feature (F5A optional).
- No rewriting of M9 history; the narrowed scope is recorded, not erased.
