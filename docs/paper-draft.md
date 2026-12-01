# CertCore: A Small Trusted Certificate Kernel for Abstract Interpretation

**Draft — M12.2, 2026-12-01.** Target length: 8 pages. This is a working draft,
not a submission-ready paper. The theorem-status table and limitation section are
deliberately conservative.

## Abstract

CertCore is a certifying abstract-interpretation kernel: an untrusted analyzer
proposes an inductive invariant as a certificate, and a small trusted checker
decides whether that certificate proves a program safe. The trusted side is Lean
4 with no Mathlib; the analyzer is Haskell and is deliberately outside the trust
boundary. The kernel is generic over a `CertDomain` interface, so the same
checker is used for intervals, products, and label-carrying states.

We report the engineering artifact at tag `m11`: a 30-program benchmark suite,
a 90-configuration analyzer-to-checker frontier, 10,000 mutated certificates with
zero accepted mutations and zero crashes, and a completed theorem contract with
explicit statuses. The central theorem, `check_sound`, is proved and its
`#print axioms` footprint is exactly `[propext, Quot.sound]`. Two contract items
remain open: a standalone trace-soundness theorem (T3) and an
invariant-encoder completeness theorem (T8). We treat these as limitations, not
as proved results.

## 1. Introduction

A certifying checker separates two questions:

1. **Search:** find an inductive invariant strong enough to prove a program safe.
2. **Checking:** decide whether the claimed invariant really is inductive and
   really entails safety.

The search can be arbitrary, heuristic, buggy, or adversarial. The checker must
be small enough to trust. This is the architecture used by certifying model
checkers and translation validators; CertCore applies it to abstract
interpretation over a machine-integer language.

The design target is not a new abstract domain. It is a **kernel shape**:

- a tiny executable semantics for a while-language with arrays and signed 32-bit
  arithmetic;
- a domain interface containing exactly the operations the checker needs;
- an untrusted analyzer that emits a sparse certificate;
- a total decoder that binds the certificate to the program hash;
- a proved checker that turns a certificate into `Program.safe`.

The artifact is intentionally Mathlib-free. The trusted tree is Lean's kernel
plus in-tree code; the analyzer is a separate Haskell program. This keeps the
trusted base auditable and makes the boundary architectural rather than a
comment.

### Contributions

1. A generic certificate kernel with a machine-checked soundness theorem
   (`check_sound`, T5), parameterized by a `CertDomain`.
2. A product instance (T6) and a label-simulation theorem (T9) that together
   make path-sensitive products usable without changing the kernel.
3. A total, hash-bound certificate decoder (T10) hardened against malformed
   input.
4. An empirical artifact: a 30-program suite, a 90-configuration frontier,
   a 10,000-mutation fuzzer, and a reproducible plot.
5. An honest theorem ledger: seven contract items proved, two open (T3, T8), one
   post-month (T7).

## 2. Design

### 2.1 Language and semantics

The input language is a small imperative language with:

- signed 32-bit integers (`I32`), with checked arithmetic and an observable
  stuck state on overflow or division by zero;
- mutable scalar variables and fixed-length arrays;
- assignment, array read/store, assertions, sequencing, conditionals and
  while-loops;
- a dense point numbering used by the certificate.

The front end compiles the AST to a control-flow graph. `Cmd.compile` takes a
size bound and a proof-carrying `place`, so an out-of-range write is not
representable. `Program.checkWF` rejects malformed source programs before
compilation; `Program.compile_wf` proves that every instruction the machine can
fetch has an in-range successor.

`Safe` is defined as a finite-prefix property, not a coinductive one: no run of
any length reaches a stuck or failing configuration. T2 proves the equivalent
“all runs are infinite or halt successfully” and “some final configuration”
formulations. Later proofs therefore use ordinary induction on steps.

### 2.2 Domain interface

A `CertDomain` supplies:

- `P`, a program-state invariant (array lengths, in practice);
- `Abs`, the abstract state type;
- `gamma : Abs → State → Prop`;
- `ble` (inclusion) and `ble_sound`;
- `top` and `top_sound`;
- `transfer` and `transfer_sound`;
- `join` and `join_sound`;
- `P_step`, `initOf`/`init_sound`, and `entails`/`entails_sound`;
- `isBot`/`isBot_sound`, used only to skip an infeasible bot-target edge.

The interval instance is the production domain. The product combinator builds
`D₁ × D₂` componentwise, with the product proofs discharged from the component
proofs. The flat label domain is equality-based bookkeeping; it proves no safety
predicate by itself.

### 2.3 Certificate

A certificate contains:

- a format tag and a 64-character `program_hash`;
- a domain tag;
- label metadata (flat, size 1 or a power of two up to 64);
- an entry point/label and state;
- sparse `(point, label, state)` cells.

Missing cells mean top. An explicit `bot` cell means unreachable. The decoder
is total: malformed JSON, wrong hashes, duplicate keys, out-of-range points,
inverted intervals, unknown variables and unsupported domains return a typed
diagnostic, never a crash. T10 states that a successful decode yields a
structurally well-formed, hash-bound certificate.

### 2.4 Checker

The checker performs four obligations:

1. the entry state is initialized and included in the certificate entry;
2. every edge between covered `(point, label)` cells is included after transfer;
3. every covered state entails the safety predicate at its point;
4. the certificate shape and source program are well formed.

Edges into an explicit bot target are accepted only when the domain’s `isBot`
predicate proves the transferred state empty. This is the M10 bot-edge fix: it
restores precision for label-specific infeasible branches without turning bot
into a free pass. The proof uses the disjunction “transfer is bot, or the target
cell covers it”, and `step_progress` eliminates the impossible branch with
`isBot_sound`.

### 2.5 Trust boundary

Trusted:

- Lean kernel and toolchain;
- the in-tree parsers, semantics, interval domain, checker and decoder;
- the generic `CertDomain` soundness fields.

Untrusted:

- the Haskell fixpoint analyzer, widening, label instrumentation and emitter;
- the repair loop;
- the Python benchmark/fuzzer/plot harness;
- the certificates themselves.

A bug outside the boundary can cause a rejection or a bad candidate, not an
accepted unsafe program, assuming the trusted theorem and its assumptions hold.

## 3. Theorems

The contract has ten entries. T1–T6, T8–T10 are in-month; T7 is post-month.

| ID | Result | Status |
|---|---|---|
| T1 | `step_det`: compiled step determinism | proved |
| T2 | `safe_iff` / `safe_iff_exists`: finite-prefix equivalences | proved |
| T3 | `run_sound`: trace soundness | **todo** |
| T4 | interval `ble`/`join`/`transfer`/`top`/`entails` soundness | proved (intervals) |
| T5 | `check_sound` | proved |
| T6 | product soundness | proved |
| T7 | reduced-product soundness | post-month |
| T8 | `encode_accepts`: invariant encoder completeness | **todo** |
| T9 | `label_sim`: instrumented-step simulation | proved |
| T10 | `decode_sound`: total decoder soundness | proved |

### 3.1 T5 — the kernel theorem

Lean statement (`Proofs.lean`):

```lean
theorem check_sound {D : CertDomain} {p : Program} {cert : Certificate D.Abs}
    (hP : D.P (State.init p)) (h : check D p cert = .ok ()) :
    Program.safe p
```

`Program.safe` includes `Program.WF`. The proof has four parts:

1. `check_parts` exposes source WF, certificate WF, init, edge and safety
   obligations.
2. `init_inv` combines the entry obligation with `initOf_sound`.
3. `run_inv` is the step induction: if the current covered state is in the
   certificate and the safety obligation holds, the next state is covered by the
   successor label/cell.
4. `step_progress` supplies the next covered cell and `P` preservation.

The induction is over the compiled step machine, not over the source syntax.
`step_edge` is the operational bridge between a successful `step` and the edge
obligation. The bot-target case is eliminated by the `isBot_sound` disjunction
described in §2.4.

The audit checks the exact footprint:

```text
'CertCore.check_sound' depends on axioms: [propext, Quot.sound]
```

### 3.2 T6 — product

`productDomain A B` is componentwise. The three exported theorems
`product_ble_sound`, `product_transfer_sound`, `product_join_sound` are immediate
instantiations of the component fields. The checker has no product special case;
genericity is exercised by using the same `check` over the product.

### 3.3 T9 — labels

`Instrumented.stepSharp` updates a branch-history label:

- true branch: `(2*l + 1) mod width`;
- false branch: `(2*l) mod width`;
- atomic: unchanged.

T9 states:

```lean
stepSharp cfg p s k = some (p', s', k') ↔
  step cfg p s = some (p', s') ∧ k' = labelAfter cfg p s k
```

The forward direction projects the instrumented step; the reverse lifts an
ordinary step and computes the label. `label_sim_none` covers the error half.
This is what lets label depth be a real product dimension rather than a
post-hoc annotation. Coverage of only routing/label bookkeeping is deliberate:
the full `D × Flat(K)` construction is a carrier instance, not the production
checker path (C3 narrowed).

### 3.4 T4 and T10

T4 is proved for the interval instance: endpoint inclusion, hull join, top,
assignment/array transfer, guard refinement, safety entailment and init. Other
domains remain M6/M7 work.

T10 is `decode_sound`. It is a correctness requirement, not hardening: a
certifying checker has an adversarial input model even when its analyzer is
trusted. The decoder additionally has a 12-case adversarial test (M11.2) and a
10,000-mutation fuzzer (M10.3/M11.1).

## 4. Evaluation

### 4.1 Suite

The M10.1 suite has 30 programs in five families:

| Family | Programs |
|---|---:|
| straight-line | 6 |
| loops | 6 |
| arrays | 6 |
| path-sensitive | 6 |
| kernels | 6 |

Twenty-two are semantically safe and eight unsafe. The expectations are manual
and are not produced by the analyzer. Unsafe programs are retained, not filtered.

### 4.2 Frontier

The M10.2 harness runs all 30 programs at label depths 0/1/2.

| Depth | Accepted / safe | Median accepted bytes | Median check ms |
|---:|---:|---:|---:|
| 0 | 9 / 22 | 491 | 231.26 |
| 1 | 10 / 22 | 650 | 228.73 |
| 2 | 12 / 22 | 1167.5 | 227.53 |

Across 90 configurations there are **31 accepts**, **35 rejected-safe rows**,
**10 never-certified safe programs**, and **zero accepted unsafe programs**.
Depth buys three accepts over depth 0, while median accepted certificate size
grows by about 138%. Checker time is roughly flat, but these are single-run
wall-clock numbers including process startup; they are not a statistical
benchmark.

The ten never-certified programs are five loop/array/accumulator variants,
`array-read-store`, `array-sum`, the two sum kernels and `gcd`. The dominant
causes are interval widening, array content loss and multiplication precision.
The bot-edge fix improved the frontier from 24 to 31 accepts by accepting
infeasible label-specific edges only when the transfer is proved empty.

### 4.3 Mutation fuzzing

The M10.3 fuzzer checks 10,000 mutated golden certificates through a
single-process batch checker:

| Mutations | Accepts | Rejects | Malformed | Crashes |
|---:|---:|---:|---:|---:|
| 10,000 | **0** | 1,600 | 8,400 | **0** |

The malformed majority is expected from structural/hash mutations. The result
supports the decoder boundary; it is not a coverage metric for the semantic
checker. The M11.1 triage gate fails if a future run reports an accept or crash.

### 4.4 `ble` microbenchmark

A compiled Lean benchmark selects bot/singleton/top/wide intervals at runtime
and calls `ble`/`bleAbs` 50M times per run, 10 runs:

| Variant | `ble` ns/check | `bleAbs` ns/check |
|---|---:|---:|
| Control | 13.1097 | 54.4085 |
| Inline | **11.7741** | **52.7294** |

Inlining `leLo`/`leHi`/`ble`/`bleAbs` gives a 10.2% / 3.1% improvement with no
proof changes. An earlier constant-input benchmark (~1.1 ns) was invalid because
the comparison could be folded; it is retained only as a superseded experiment.
We did not port `I32` to `UInt64`: the dynamic path is fast enough, and the port
would touch the whole arithmetic proof stack.

### 4.5 Verification

At tag `m11`: `lake build` 67 jobs, 40/40 Lean tests, the exact `check_sound`
axiom footprint, and the 10,000-mutation zero-accept/zero-crash result. CI runs
the suite validator, frontier harness, fuzzer, triage, plot, failure analysis,
adversarial decoder test and axiom-footprint gate.

## 5. Threats to validity

**C3 is narrowed.** The label frontier measures routing/bookkeeping, not a
production `D × Flat(K)` product. The product instance exists and is proved, but
the experimental analyzer path uses label-aware routing. Claims about “product
precision” must not be read into the 31-accept number.

**T3 and T8 are open.** There is no standalone `run_sound`, and no
`encode_accepts`/invariant encoder. T5’s `run_inv` is an internal trace invariant,
not T3; `CertJson.encode` is a wire encoder, not T8. Soundness (T5) is proved;
two-sided usability is not.

**T7 is post-month.** The reduced-product results are not part of this artifact.

**Semantic expectations are manual.** The 22/8 split was human-reviewed, not
oracle-checked. The 10 never-certified programs are deliberately retained, but a
misclassified program would change the frontier.

**Timing is coarse.** The frontier uses one run per configuration including
process startup; confidence intervals and repeated runs are future work. The
`ble` benchmark is isolated but machine-specific.

**Fuzzing is not exhaustive.** The mutation mix is weighted toward malformed
certificates (8,400/10,000); only 1,600 reach the semantic checker. Zero accepts
is evidence for the tested distribution, not a proof of universal robustness.

**T4 is interval-only.** Product soundness is generic, but no second
safety-proving domain is evaluated.

## 6. Related work

CertCore follows the certifying-checker tradition: an untrusted producer emits a
certificate, and a small checker validates it. Abstract interpretation supplies
the invariant language and transfer functions; product domains and label
products supply precision; translation validation supplies the discipline of
checking a candidate rather than trusting the producer. The artifact’s
distinguishing choice is the **generic `CertDomain` interface plus a
Mathlib-free Lean kernel**, so the same checker serves interval, product and
label-carrying instances.

## 7. Conclusion

CertCore is a small, auditable certificate kernel for abstract interpretation.
The trusted checker proves `check_sound` with an exact `[propext, Quot.sound]`
footprint; the untrusted Haskell analyzer finds certificates; the artifact ships
a 30-program suite, a 90-configuration frontier, a 10,000-mutation fuzzer and a
reproducible plot. The result is deliberately bounded: T3 and T8 are open, T7 is
post-month, C3 is routing-only, and the frontier still rejects ten safe programs.
Those limits are part of the artifact, not footnotes.

## Appendix A — Reproduction

```console
$ lake build
$ lake env lean lean/Tests/AdversarialDecode.lean
$ python bench/check_suite.py
$ python bench/fuzz_certs.py --count 10000 --seed 2026
$ python bench/triage_mutations.py
$ python bench/check_axiom_footprint.py
$ python bench/run_frontier.py
$ python bench/plot_frontier.py
$ python bench/analyze_failures.py
```

The Haskell analyzer is built with Cabal; the certificate/frontier commands are
documented in [`bench/README.md`](../bench/README.md). The TCB and exact audit
are in [`TCB.md`](TCB.md); theorem status is in [`THEOREMS.md`](THEOREMS.md).
