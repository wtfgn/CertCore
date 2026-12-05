# CertCore: A Verified Certificate Kernel for Abstract Interpretation

**Project report (Part 1 of 2) — Motivation, Background, Related Work, and Design**

*Audience: readers with basic imperative-programming knowledge and no prior
exposure to program verification. Background concepts are introduced where
needed and expanded in [Appendix A](background-tutorial.md). Part 2 —
[implementation and results](CertCore-implementation-results.md) — covers the
system internals and the evaluation.*

---

## Abstract

Testing can find bugs, but it cannot prove their absence: no finite set of
test runs rules out the one input that makes a program divide by zero, overflow
a 32-bit integer, or read past the end of an array. *Formal verification*
proves such properties mathematically, but a full verification of a realistic
program is expensive and requires deep expertise.

This project, **CertCore**, explores a middle path that goes back to the idea
of *proof-carrying code*: separate the hard job — *finding* a proof that a
program is safe — from the easy job — *checking* one. An untrusted analyzer
writes its proposed safety proof down as a data file called a **certificate**;
a small, independently verified checker then re-derives every obligation from
the program itself and accepts the certificate only if all of them hold.

The checker is implemented in the Lean 4 theorem prover, and the project's
central theorem is machine-checked: *if the checker accepts a certificate for
a program, then the program really is safe.* The theorem rests on exactly two
standard axioms of Lean's logic (nothing else, and no unproved placeholders).
The analyzer is written in a different language (Haskell) precisely so that it
cannot be part of the trusted core.

On a benchmark of 30 small programs, the analyzer produces certifying
certificates for 12 of the 22 safe programs, and never for any of the 8
unsafe ones; 10,000 mutated and corrupted certificates are all rejected
without a single crash or false acceptance. The project is deliberately
honest about what it does not do: it proves *soundness* ("never accept a bad
program"), not *completeness* ("always accept a good one"), and two planned
theorems are explicitly deferred.

---

## 1. Introduction and motivation

### 1.1 The story of the problem: small mistakes, large failures

Consider three everyday kinds of programming mistakes:

1. **Integer overflow.** A value computed as a 32-bit integer exceeds
   2,147,483,647. In many languages the result silently *wraps around* to a
   negative number. Real consequences have been severe: in 1996, the maiden
   flight of the Ariane 5 rocket was destroyed 37 seconds after launch because
   a 64-bit horizontal-velocity value was stored into a 16-bit variable and
   overflowed; in 2015, the "Stagefright" family of Android vulnerabilities
   exploited integer overflows to escape into memory that should have been
   unreachable.
2. **Division by zero.** A denominator computed from user input is zero. The
   program crashes — or, in embedded software, halts a machine that must not
   halt.
3. **Out-of-bounds access.** An index `i` used in `a[i]` is negative or too
   large. This is the classic *buffer overflow*: the program reads or writes
   memory it does not own, which is the root cause of a large fraction of all
   published security vulnerabilities.

These failures share a structure: the bug is a single arithmetic or indexing
operation; the danger comes from the fact that *no one can predict all the
values that operation will see during the program's lifetime*.

### 1.2 Why testing cannot settle the question

The standard defence is testing: run the program on many inputs and check that
nothing bad happens. Testing is indispensable, but it has a fundamental
asymmetry: a failing test proves the program *unsafe*, while a passing test
suite only shows that *the tested inputs* were fine. The famous Dijkstra
remark applies: testing can show the presence of bugs, never their absence.

For safety properties the gap is worse than usual. A buffer-overflow bug may
lie dormant behind one specific combination of values; the input space of
even a tiny program is astronomically large (a program reading three 32-bit
integers has 2⁹⁶ ≈ 8 × 10²⁸ possible inputs). No practical number of tests
covers it. Something other than enumeration is needed.

### 1.3 Verification: proving instead of sampling

*Formal verification* replaces sampling with a mathematical argument: give the
program a precise meaning (its **semantics**, §A.1), state the property
precisely ("this program never overflows, never divides by zero, never
accesses an array out of bounds"), and *prove* the property holds for **all**
inputs and **all** executions.

The classical tool for such proofs is the **invariant** (§A.3): a claim about
the program state that is true every time execution reaches a given point.
Invariants make induction possible: if the invariant holds at the entry, and
every single step of the machine preserves it, then it holds at every
reachable point — and if it implies the risky operations are safe, the whole
program is proved safe.

The catch has always been the two words *finding* and *proving*. Finding an
invariant strong enough to prove safety is an act of creativity (for loops it
can require genuinely new insight). Mechanically checking that a proposed
invariant is correct is, by contrast, almost trivial — a handful of
comparisons per program point.

### 1.4 Two expensive options, and the third way

Historically, verification has faced a dilemma:

- **Verify the analyzer.** Build a static analyzer whose every heuristic is
  mathematically proved correct. This is the approach of Verasco, a verified
  C static analyzer in Coq [Jourdan et al. 2015]. It gives the strongest
  guarantee — but proving a whole analyzer correct is a multi-person-year
  effort, and every new analysis technique must be re-proved before it can be
  added.
- **Trust the analyzer.** Use an unverified industrial analyzer (such as
  Astrée [Cousot et al. 2005]) whose soundness rests on testing and
  reputation. Powerful in practice, but a bug in the analyzer is a bug in the
  verdict.

There is a third way, pioneered by Necula's **proof-carrying code** (PCC)
[Necula 1997; Necula & Lee 1998]: keep the powerful, unverified analyzer, but
make it *produce evidence* — a certificate — and route every verdict through a
**tiny checker** that recomputes and re-verifies the evidence from scratch. The
trust boundary then surrounds only the checker (small enough to audit line by
line, or to verify in a theorem prover), while the analyzer can be as
complicated, heuristic, and buggy as its authors like: the worst a broken
analyzer can do is emit a certificate the checker rejects. **A bug in the
producer costs time; it cannot buy a false verdict.**

### 1.5 What this project is

CertCore realises this third way for a small but non-trivial language and one
important property class:

- **Language.** `Imp`, a while-language with signed 32-bit integers,
  variables, fixed-length arrays, arithmetic (`+ − × ÷`), comparisons,
  boolean conditions, `assert`, `if`/`else`, `while`, and sequencing.
- **Property.** *Safety*: no execution ever gets stuck on a division by zero,
  a signed overflow, an out-of-bounds array access, or a failed assertion
  (§A.2).
- **Trusted side.** A Lean 4 checker (~290 lines) with a machine-checked
  theorem: **if the checker accepts a certificate, the program is safe.** The
  proof uses only the two standard axioms of Lean's logic, with no unproved
  placeholders.
- **Untrusted side.** A Haskell analyzer that searches for certificates
  (fixpoint iteration, widening, path labelling), plus a Python harness for
  benchmarking and fuzzing.
- **Honest accounting.** The project documents precisely what it proves
  (soundness) and what it does not (completeness, termination, real C), and
  publishes the measured gap between its original goal and its actual result.

---

## 2. Background in brief

This section compresses the appendix; every claim here is expanded there.

**Semantics (§A.1).** `Imp`'s meaning is defined by a small-step relation: a
configuration `(point, state)` steps to the next configuration, or is
**stuck** when an operation has no legal result. The semantics is written as
an ordinary function, so "the program goes wrong" is a precise mathematical
statement.

**Safety (§A.2).** A program is *safe* if no finite run ever gets stuck.
Notice what this deliberately excludes: termination. An infinite loop is safe;
it is merely non-terminating, and termination is a separate property the
project does not judge.

**Invariants (§A.3).** A certificate is a table of invariant claims, one per
program point (and per *label*, §A.4.3). A certificate is valid exactly when
three obligation families hold: the entry claim holds initially; every step
carries the claim at its source to the claim at its target; and every claim
implies the local hazard is impossible.

**Abstract interpretation (§A.4).** The analyzer computes with *intervals*
("`x` is between 2 and 9") instead of concrete values. Transfers, inclusion
checks, joins, and widening are the four operations; **widening** is the
deliberate loss of precision that guarantees the computation terminates, and
it is the main reason safe programs get rejected.

**Soundness vs. completeness (§A.4.3).** Soundness ("the verdict never lies")
is proved and is the project's guarantee. Completeness ("every safe program
gets accepted") is *not* claimed — and, in fact, is measurably absent.

**Certificates and TCBs (§A.5, §A.6).** The certificate is the interface
between an untrusted producer and a trusted checker. The *trusted computing
base* is everything the guarantee silently assumes, and the project audits its
proofs down to the axioms they use.

---

## 3. Problem statement and scope

### 3.1 The language: Imp

Imp is a small imperative language designed to be *big enough to be
interesting, small enough to verify*. Its surface syntax (full specification
in `docs/specs/imp-syntax.md`):

```text
array a[10];            // declare array a of constant length 10
x := 4;                 // assignment
a[i] := v;              // array store (index i must be in bounds)
skip;                   // do nothing
assert (y == 2);        // assertion: execution is stuck if the condition is false
if (b) { ... } else { ... }
while (b) { ... }       // loops; no break/continue
```

Expressions contain constants, variables, `+ - * /`, array reads `a[i]`, and
array length `len(a)`. Conditions are comparisons (`== != < <= > >=`) combined
with `!`, `&&`, `||` — note that `&&` and `||` are **strict**: both operands
are always evaluated (unlike C's short-circuiting), a deliberate choice that
makes every safety obligation unconditional and the semantics easier to prove
against (§6.2). Division truncates toward zero, like C. Every statement in the
source is labelled with a dense program point `0, 1, 2, …`; the certificate
and the checker are indexed by these points.

### 3.2 The property to verify

Precisely, evaluation gets **stuck** (returns "no result") in exactly these
cases:

1. division by zero, or `−2³¹ / −1` (the one division whose result does not
   fit in 32 bits);
2. signed overflow in `+`, `−`, or `×`;
3. an array read or store whose index is outside `[0, len(a))`;
4. an `assert` whose condition is false (or fails to evaluate).

A program is **safe** if, from the initial state (all variables zero, every
array zero-filled to its declared length), no run of any length gets stuck
(formally: for every fuel amount `n`, the `n`-step run does not get stuck).

### 3.3 The formal objectives: the T1–T10 contract

The project runs on an explicit ten-item theorem contract
(`docs/core/THEOREMS.md`), summarised here:

| ID | Theorem | Status at release |
|---|---|---|
| T1 | The step relation is deterministic | proved |
| T2 | Three formulations of safety agree | proved |
| T3 | Transfer soundness over full traces | proved (edge-annotated form) |
| T4 | The interval domain's operations are sound | proved (intervals) |
| T5 | **`check_sound`: acceptance implies safety** | **proved** |
| T6 | Products of domains are sound | proved |
| T7 | Reduced products are sound | *post-month* (not done) |
| T8 | `encode_accepts`: valid invariants get accepted | *post-month* (not done) |
| T9 | Instrumented (labelled) steps simulate real steps | proved |
| T10 | The certificate decoder accepts only well-formed, hash-bound input | proved |

T5 is the load-bearing theorem of the whole project. T7 and T8 are the
completeness-side theorems and are honestly reported as not implemented;
§8 and §9 explain why that matters and what it costs.

### 3.4 What is deliberately out of scope

The project publishes a scope fence (`docs/core/NONGOALS.md`). Excluded by
decision, not by accident: C or any real instruction set (the language is a
fixture for the kernel, not the point); floating point; procedures and
recursion; heap, pointers and aliasing; concurrency; certificates of
*unsafety* (the checker says "not certified", never "here is a counterexample
run"); and head-to-head benchmark claims against industrial tools.

---

## 4. Related work

### 4.1 Proof-carrying code

Necula's PCC [Necula 1997; Necula & Lee 1998] established the producer/checker
split: untrusted code arrives with a proof of a safety policy, and a small
verifier checks the proof before execution. Appel's foundational PCC [Appel &
Felty 2000] went further, insisting the *checker's* soundness also be proved
with respect to a machine-level semantics. CertCore is squarely in this
tradition, with one modern twist: the safety policy is "no stuck state" for a
defined language, and the checker's soundness is proved *in Lean* with an
audited axiom footprint (§6.12).

### 4.2 Certifying compilers and translation validation

The same architecture appears wherever an untrusted complex tool's output must
be trusted: Necula and Lee's certifying compiler [1998], translation
validation [Pnueli, Siegel & Singerman 1998], CompCert — a C compiler whose
passes are proved correct in Coq [Leroy 2009] — and modern LLVM-oriented
bounded validation such as Alive2 [Lopes et al. 2021]. CertCore's certificate
plays the role the validator plays there: the object that carries evidence
across the trust boundary.

### 4.3 Certified abstract interpretation

Closest to this project: Besson, Jensen and Pichardie showed how to *compress*
an abstract-interpretation fixpoint into a certificate a checker replays
[Besson, Jensen & Pichardie 2006]; Fouilhé, Monniaux and Périn generated
certificates for the polyhedra domain [2013]. Verasco [Jourdan et al. 2015]
took the opposite branch of the dilemma from §1.4: it *verified the analyzer
itself* in Coq. Verasco's guarantee is stronger (the engine can never lie,
for every program), but every new domain and widening must be re-proved
inside the verified engine.

### 4.4 Trace partitioning

Loops and branches lose precision when unrelated paths are merged; Mauborgne
and Rival's *trace partitioning* [2005] keeps path contexts apart during the
analysis. CertCore uses a finite, cheap form of this idea — branch-history
**labels** — and proves (T9) that the labelled machine simulates the real one
(§6.9). The project is careful to call its label machinery "routing-only":
it is a real partition dimension, but not a production reduced product.

### 4.5 Industrial context

Astrée [Cousot et al. 2005] demonstrated that sound abstract interpretation
can fly in practice (it proved absence of runtime errors in Airbus
flight-control code) — but at the cost of a large trusted codebase. At the
opposite end of the spectrum, SMT-solver proof certificates such as SMTCoq
[Ekici et al. 2017] make *solvers* replayable, and refinement-type tools such
as CN [Pulte et al. 2023] push annotations into real C. The survey of
*certifying algorithms* [McConnell et al. 2011] documents how broadly the
producer/checker pattern applies.

### 4.6 The gap this project addresses

Putting the strands together, the gap CertCore targets is narrow and concrete:
**a small, auditable, generic-domain certificate checker whose soundness is
machine-checked in a mainstream interactive theorem prover, for a
machine-integer language where "safe" means "never stuck", packaged with an
untrusted analyzer and an honest measurement of what the combination can and
cannot certify.** Verasco proves the engine but is large and Coq-specific;
PCC proves checkers but historically against memory-safety policies; the
certified-abstract-interpretation line proves the *certificate format* but not
a generic kernel. CertCore does not claim to out-analyze any of them; it
claims a reusable *kernel shape* with a clean, audited trust boundary.

---

## 5. Proposed solution

### 5.1 Architecture at a glance

```text
                          ┌──────────────────────────────┐
  program.imp  ─────────► │  Lean frontend (trusted)     │
  (surface text)          │  parser → AST → CFG          │
                          │  semantics = the definition  │
                          │  of "safe"                   │
                          └──────────────┬───────────────┘
                                         │ canonical AST
                          ┌──────────────▼───────────────┐
                          │  Haskell analyzer (UNTRUSTED)│
                          │  fixpoint + widening + labels│
                          │  → certificate (JSON)        │
                          └──────────────┬───────────────┘
                                         │ certificate bytes
                          ┌──────────────▼───────────────┐
                          │  Lean checker (trusted)      │
                          │  decode → bind hash →        │
                          │  check shape/init/edges/     │
                          │  safety → accept | reject    │
                          └──────────────────────────────┘
```

Three properties define the design:

1. **Soundness (proved).** `check_sound` states that acceptance implies
   `Program.safe`. The checker re-derives every edge and every obligation
   from the program AST — the certificate supplies *claims*, never edges, so a
   hostile certificate cannot invent a successor or skip a hazard.
2. **Smallness (audited).** The trusted tree is Mathlib-free Lean, roughly
   7,500 lines including the proofs; the checker itself is ~290 lines. The
   axiom footprint of the main theorem is exactly `[propext, Quot.sound]`,
   enforced by a scripted audit.
3. **Genericity (designed).** The checker is parameterised by a `CertDomain`
   interface; the interval domain is one instance, products and label carriers
   are others, and a new domain plugs in without touching the kernel.

### 5.2 The pipeline, as a user experiences it

```console
$ lake build                                             # build the trusted checker
$ lake exe certcore check examples/golden.imp examples/golden.cert.json
accept
$ lake exe certcore check examples/golden.imp examples/golden-bad-edge.cert.json
reject: edge point=1 label=0                              # exit code 1
$ lake exe certcore check examples/golden.imp examples/golden-bad-hash.cert.json
malformed certificate: hashMismatch ...                   # exit code 2
```

Exit codes are typed: `0` accept, `1` semantic reject, `2` malformed
input. The Haskell analyzer produces certificates from the canonical AST:

```console
$ lake exe certcore ast examples/golden.imp > golden.ast.json
$ certcore-analyze --depth 0 golden.ast.json golden.cert.json
$ lake exe certcore check examples/golden.imp golden.cert.json
accept
```

and a demo script (`python bench/demo.py`) chains analyzer → checker →
mutation → rejection in under two seconds.

### 5.3 Use cases

- **Trust-boundary reduction.** A team that wants to deploy an aggressive,
  fast-moving analyzer (new domains, heuristics, widening tricks) can keep
  *this* kernel as the final gate: analyzer bugs surface as rejections, never
  as false verdicts.
- **Certificate as build artifact.** An accept is reproducible evidence: a
  certificate checked today can be re-checked tomorrow, on different hardware,
  by a different party — the checker is small and the audit is one command.
- **Teaching.** The whole pipeline — parser, semantics, domain, checker,
  theorem — is readable in one sitting, which makes it a working illustration
  of how a proof-checking compiler actually fits together.
- **A blueprint for retargeting.** The kernel is generic over the domain; the
  language is deliberately a fixture. Porting the pattern to eBPF-style
  verifiers or bytecode checkers means replacing `Imp`'s semantics, not
  re-inventing the checker (§9).

### 5.4 Why this shape, and what it deliberately refuses to be

The boundary between Haskell and Lean is *architectural*: two languages, so
the analyzer physically cannot call into the trusted kernel. Everything the
analyzer emits is treated as untrusted input — the checker re-decodes and
re-verifies every byte. What the project refuses to claim is equally designed:
no completeness (T8 is post-month), no termination, no second production
domain, no counterexample certificates. Part 2 now descends into the
implementation and shows how each piece earns its place in this picture.

*Continue reading: [Part 2 — implementation and results](CertCore-implementation-results.md).*
