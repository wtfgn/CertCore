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

We report the engineering artifact at tag `m12`: a 30-program benchmark suite,
a 90-configuration analyzer-to-checker frontier, 10,000 mutated certificates with
zero accepted mutations and zero crashes, and a completed theorem contract with
explicit statuses. The central theorem, `check_sound`, is proved and its
`#print axioms` footprint is exactly `[propext, Quot.sound]`. One contract item
remains open — an invariant-encoder completeness theorem (T8). T3 is proved in
an edge-annotated form; the plan’s `run n` statement was revised because `run`
erases the branch choice.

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
5. An honest theorem ledger: eight contract items proved, one open (T8), one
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

### 2.6 What the kernel does not do

The kernel does not find invariants, widen loops, infer array contents, or
search for disjunctions. It does not know that a predicate is the “intended”
one; it only checks that the claimed map is inductive and entails the safety
obligations. This is why the untrusted analyzer can be replaced without
re-proving the kernel.

The kernel also does not prove that its input program is *meaningful* beyond
`Program.WF`: dense points, declared arrays, assigned reads and resource bounds.
The operational semantics is the definition of meaning; a malformed AST is
rejected rather than assigned a semantics. This is a deliberate boundary, not a
claim that all source programs are sensible.

Finally, the kernel does not prove that a rejected certificate is *invalid*.
Rejection can mean a false obligation, a malformed input, or an imprecision in
the checker's decision procedure. The artifact therefore reports diagnostics,
not a binary oracle of program safety.

## 3. Theorems

The contract has ten entries. T1–T6, T9 and T10 are in-month; T8 is post-month;
T7 is post-month.

| ID | Result | Status |
|---|---|---|
| T1 | `step_det`: compiled step determinism | proved |
| T2 | `safe_iff` / `safe_iff_exists`: finite-prefix equivalences | proved |
| T3 | `run_sound`: trace soundness, edge-annotated | proved (statement revised) |
| T4 | interval `ble`/`join`/`transfer`/`top`/`entails` soundness | proved (intervals) |
| T5 | `check_sound` | proved |
| T6 | product soundness | proved |
| T7 | reduced-product soundness | post-month |
| T8 | `encode_accepts`: invariant encoder completeness | post-month |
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

### 3.5 T3, T8 and statement revisions

**T3 (`run_sound`).** The plan’s statement used `run n s`, but `run` returns only
the final configuration. It does not record which branch edge was taken, and
`step_edge` is existential, so `transferStar n a` has no sequence to consume.
We added an edge-annotated run:

```lean
runEdges cfg n p s = some (edges, q, s')
```

and proved `run_sound` over `transferStar D edges a`, including `P` and `gamma`
preservation. `CFG.runEdges_run` projects the edge-annotated run back to ordinary
`run`. This is a genuine trace-soundness theorem, but it is a **statement
revision**, not a proof of the literal plan statement. The audit footprint is
`[propext, Quot.sound]` for both `run_sound` and `runEdges_run`.

**T8 (`encode_accepts`).** Soundness alone is satisfied by a checker that rejects
everything. A usability theorem would say that every genuine inductive invariant
has a certificate the checker accepts, given an entailment hypothesis. No
invariant encoder or `encode_accepts` declaration exists; `CertJson.encode` is
only the wire encoder for a certificate the analyzer already built. T8 is
post-month.

**T7.** The reduced-product theorem is post-month. The product instance exists
and is proved (T6), but no reduction is claimed.

These gaps are reported as limitations in §5. They do not weaken T5 itself, but
they limit the paper's completeness claim.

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

### 4.3 Configurations are not programs

The headline “31 accepts” counts **configurations**, not programs. The accepted
set covers only 12 unique programs:

```text
abs, arith-add, arith-sub, array-len, array-loop, const-assert,
div-ok, if-bot-arm, if-one, if-same-value, if-two-demo, max
```

Eighteen of the 30 programs are not certified at any depth. Ten of those are
safe programs that no configuration certifies; the remaining eight are the
intentionally retained unsafe programs. This distinction matters for the DoD
(which asks for ≥25/30 benchmarks) and for any reader comparing the paper to a
percentage table.

The depth breakdown is also not monotone per program: `if-one` and
`if-two-demo` become accepted only at greater depth, while the loop failures
remain at all depths. A single “accepted at depth 2” number would hide that.

### 4.4 Mutation fuzzing

The M10.3 fuzzer checks 10,000 mutated golden certificates through a
single-process batch checker:

| Mutations | Accepts | Rejects | Malformed | Crashes |
|---:|---:|---:|---:|---:|
| 10,000 | **0** | 1,600 | 8,400 | **0** |

The malformed majority is expected from structural/hash mutations. The result
supports the decoder boundary; it is not a coverage metric for the semantic
checker. The M11.1 triage gate fails if a future run reports an accept or crash.

### 4.5 `ble` microbenchmark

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

### 4.6 Verification

At tag `m12`: `lake build` 67 jobs, 40/40 Lean tests, the exact `check_sound`
axiom footprint, and the 10,000-mutation zero-accept/zero-crash result. CI runs
the suite validator, frontier harness, fuzzer, triage, plot, failure analysis,
adversarial decoder test and axiom-footprint gate.

### 4.7 Methodology and reproducibility

The measurements are generated by committed scripts under `bench/`, not by a
notebook. The suite manifest records the semantic expectation and rationale for
each program; `check_suite.py` verifies the canonical AST fixtures. The frontier
harness re-runs the analyzer and checker and records verdicts, bytes and times;
the plot and failure analysis read that CSV. The mutation fuzzer uses the
single-process batch checker, so 10,000 cases complete in about 1.5 seconds.
The M12.4 clean-clone test exercised the Lean build, Haskell build and all
Python gates from a fresh checkout.

This is reproducibility, not statistical rigor. Timings are one run per
configuration; a paper-quality evaluation would repeat runs on fixed hardware
and report distributions. The semantic suite labels are manually reviewed, not
generated by a reference oracle. The fuzzer's zero accepts is evidence over its
mutation distribution, not a proof over all malformed inputs.

### 4.8 What the frontier says

The depth axis buys **path sensitivity**, not general precision. It moves
`if-one` and `if-two-demo` from rejected to accepted, but it does not rescue the
loop, array or GCD cases: their bottleneck is the transfer/widening, not the
partition. This is consistent with the C3 narrowing: label depth is a routing
dimension, and a routing dimension can only help when the branch outcome is the
reason the plain interval loses the proof.

The certificate-size cost is real. Median accepted bytes grow from 491 at depth
0 to 1,167.5 at depth 2 (about 2.4×), while checker medians stay roughly flat.
The frontier therefore supports a conditional statement: for branch-sensitive
programs, a few hundred extra bytes buy a proof; for loop/array programs, they do
not, because the certified state is already lost before labeling.

This suggests two concrete follow-ups. First, a product of intervals with a
relational or array-content domain would attack the dominant failure categories
rather than adding more labels. Second, the bot-edge fix shows that label
precision can be lost at the **checker** boundary even when the analyzer has the
right state; future label work should include reachability/bot contracts in the
certificate, not only analyzer routing.

## 5. Threats to validity

**C3 is narrowed.** The label frontier measures routing/bookkeeping, not a
production `D × Flat(K)` product. The product instance exists and is proved, but
the experimental analyzer path uses label-aware routing. Claims about “product
precision” must not be read into the 31-accept number.

**T3 is proved with a revised statement; T8 is post-month.** T3’s literal `run n`
statement was not definable because `run` erases the branch choice; the proved
`run_sound` uses `runEdges`. There is no `encode_accepts`/invariant encoder.
`CertJson.encode` is a wire encoder, not T8. Soundness (T5) is proved;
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

**Construction validity.** The 30-program suite is author-selected, not a random
sample. It deliberately includes pathological arrays, loops and infeasible
branches, so the accept rate should not be read as representative of real code.
The unsafe programs are retained to test rejection, not to estimate precision.

**Internal validity.** The Haskell analyzer mirrors the Lean transfer by hand.
The M5.7 differential test and the M10 frontier reduce the risk of semantic
drift, but they do not prove the mirror correct. The trusted side re-decodes and
re-checks every certificate, so drift causes rejection, not an unsafe accept.

**External validity.** The language is small: no procedures, heap, concurrency
or C. The product theorem is generic, but the evaluation does not instantiate a
second safety-proving domain. Claims about “abstract interpretation in general”
would be too strong.

**DoD mismatch.** The project's definition of done asks for ≥25/30 certified
benchmarks. The measured artifact certifies 12 unique programs (31/90
configurations). We report the gap instead of redefining the benchmark after the
fact. The frontier is the intended result; the DoD line is not met as written.

**No baseline comparison.** There is no head-to-head against Verasco, Astrée or a
production analyzer. Their languages, toolchains and trust boundaries differ;
the artifact measures certificate size and checker time within CertCore instead.

## 6. Related work

CertCore follows the proof-carrying-code and certifying-compiler tradition:
Necula and Lee separate an untrusted producer from a small checker [1,2], and
later work extends the idea to semantic models and machine code [3]. The
certificate is the interface; the checker does not trust the producer.

Certified abstract interpretation is the closest technical relative. Besson,
Jensen and Pichardie compress fixpoints into certificates that a checker can
replay [4]. CertCore adopts the same producer/checker split but makes the domain
a first-class `CertDomain` structure, so a product or a label-carrying instance
reuses the same `check` rather than a new checker. Fouilhé, Monniaux and Périn
generate certificates for polyhedra [6]; CertCore's certificate is deliberately
smaller in scope and its domain interface is the extension point.

Verasco is a formally verified analyzer [5]: it proves that a particular fixpoint
engine never lies. CertCore proves that a *checker* never lies, and consequently
does not need to verify the engine. The two are complementary: Verasco has the
stronger end-to-end analyzer guarantee; CertCore has the more reusable boundary
and an explicit, replayable certificate.

Trace partitioning by Mauborgne and Rival [7] is the conceptual ancestor of the
label dimension. CertCore does not claim a new partition theory; it packages a
finite branch-history label into a product and proves the simulation (T9). This
is why the paper calls C3 *routing-only*: the product machinery is real, but the
evaluated analyzer uses routing/bookkeeping rather than a production reduced
product.

Translation validation [8] checks a candidate translation rather than trusting
the translator; CertCore checks an invariant candidate rather than trusting the
analyzer. The difference is the object of validation, not the architecture.

For real-code context, CN [9] verifies systems C with separation-logic
refinement types; CertCore's language is intentionally smaller. SMTCoq [10]
certifies SAT/SMT witnesses, Alive2 [11] performs bounded translation validation
for LLVM, and the certifying-algorithms survey [12] frames the general
produce-and-check pattern. Astrée [13] is the industrial “before” picture for
abstract interpretation: powerful, but not organized around a tiny generic
certificate kernel.

The artifact's distinguishing claim is therefore narrow: a Mathlib-free Lean
kernel with a generic domain interface, an independently written analyzer, and a
measured certificate-size/checker-time frontier. It is not a new abstract domain,
a new floating-point theory, or a verified analyzer.

## 7. Conclusion

CertCore is a small, auditable certificate kernel for abstract interpretation.
The trusted checker proves `check_sound` with an exact `[propext, Quot.sound]`
footprint; the untrusted Haskell analyzer finds certificates; the artifact ships
a 30-program suite, a 90-configuration frontier, a 10,000-mutation fuzzer and a
reproducible plot. The result is deliberately bounded: T8 is post-month, T3 uses
an edge-annotated statement, T7 is post-month, C3 is routing-only, and the
frontier still rejects ten safe programs. Those limits are part of the artifact, not
footnotes.

## References

[1] G. Necula, P. Lee. Proof-Carrying Code. POPL 1997.

[2] G. Necula, P. Lee. The Design and Implementation of a Certifying Compiler.
PLDI 1998.

[3] A. Appel, A. Felty. A Semantic Model of Types and Machine Instructions for
Proof-Carrying Code. POPL 2000.

[4] F. Besson, T. Jensen, D. Pichardie. Proof-Carrying Code from Certified
Abstract Interpretation and Fixpoint Compression. TCS 364(3), 2006.

[5] J.-H. Jourdan, V. Laporte, S. Blazy, X. Leroy, D. Pichardie. A
Formally-Verified C Static Analyzer. POPL 2015.

[6] A. Fouilhé, D. Monniaux, M. Périn. Efficient Generation of Correctness
Certificates for the Abstract Domain of Polyhedra. SAS 2013.

[7] L. Mauborgne, X. Rival. Trace Partitioning in Abstract Interpretation Based
Static Analyzers. ESOP 2005.

[8] A. Pnueli, M. Siegel, E. Singerman. Translation Validation. TACAS 1998.

[9] C. Pulte et al. CN: Verifying Systems C Code with Separation-Logic
Refinement Types. POPL 2023.

[10] SMTCoq: certified checking of SAT/SMT witnesses in Coq.

[11] Alive2: bounded translation validation for LLVM.

[12] D. Bjørner et al. Certifying Algorithms (survey). Computer Science Review,
2011.

[13] P. Cousot. The Astrée Static Analysis Tool (slides).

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
documented in [`bench/README.md`](../../bench/README.md). The TCB and exact audit
are in [`TCB.md`](../core/TCB.md); theorem status is in [`THEOREMS.md`](../core/THEOREMS.md).
