# Appendix A — Background Tutorial: Program Verification for Beginners

This appendix teaches, from scratch, the small set of ideas the main report
takes for granted. It assumes you have written programs in an imperative
language (loops, arrays, conditionals) and that you know what a bug is. No
prior knowledge of verification, logic, or theorem provers is needed.

---

## A.1 Programs have a mathematical meaning

When you run a program, the computer does something: it changes memory, prints
output, or crashes. We would like to *reason* about "what a program does"
before running it, and for that we need a precise, unambiguous description of
the program's behaviour. Such a description is called a **semantics** (plural:
"the semantics of a language"). A language like C or Python has a semantics
too, but it is described informally in a large document, which is one reason
exactly predicting a C program's behaviour is hard.

### A.1.1 Configurations and small steps

A standard way to give a small language a precise meaning is **small-step
(operational) semantics** [Plotkin 1981]. The idea:

1. A **configuration** is a complete snapshot of "where the program is and
   what the memory holds". In CertCore, a configuration is a pair
   `(p, s)`: the *program point* `p` (which statement is about to run) and the
   *state* `s` (the value of every variable and every array cell).

2. A **step relation** says, for each configuration, what the *next*
   configuration is. CertCore writes this as a function:

   ```text
   step : configuration → option configuration
   ```

   `option` means the answer can be either `some (p', s')` — "the next
   configuration is `(p', s')`" — or `none` — "the program is **stuck**".

3. A **run** is a sequence of steps: `(p₀, s₀) → (p₁, s₁) → (p₂, s₂) → …`.
   The run ends when it reaches the special halt point or gets stuck.

Two phrases you will see throughout the report:

- **Stuck (or "goes wrong")**: the program tried an operation that has no
  sensible result, such as `x / 0`, an array read past the end of the array, or
  an integer addition whose answer does not fit in a 32-bit machine integer.
  In many real languages this silently wraps around or corrupts memory; in
  CertCore's language it is *defined* to be a stuck state. Making failure
  explicit is what turns "the program crashed" into a mathematical statement
  we can prove or disprove.

- **Fuel**: to discuss "runs of any length" without running forever, the
  semantics is defined over a *step budget*: `run n` performs at most `n`
  steps. This is purely a definitional device — it does not change what
  programs do.

## A.2 Safety versus termination

Programmers often equate "the program is correct" with "the program
terminates and produces the right answer". Verification separates two much
simpler properties:

- **Safety**: *nothing bad ever happens*. For CertCore, "bad" is one of four
  hazards (division by zero, signed overflow, out-of-bounds array access) plus
  a failed `assert`.
- **Liveness / termination**: *something good eventually happens* — e.g. the
  loop ends.

CertCore proves only **safety**. A striking consequence: **an infinite loop is
safe**. A loop that runs forever never divides by zero, never overflows, never
touches an array out of bounds — so under the safety property it is perfectly
well behaved (it just never finishes, which is a separate concern CertCore
deliberately does not judge).

Why is this a sensible choice? Because a huge fraction of real-world security
bugs — buffer overflows, integer-overflow exploits, division-by-zero crashes —
are safety violations. Proving safety already prevents them. Termination
proofs are a whole additional layer of difficulty and are out of scope here.

Formally, CertCore defines safety as a **finite-prefix property**:

```text
Safe := for every fuel amount n, run n (entry, initial state) ≠ none
```

In words: *no matter how many steps you look at, the program never gets
stuck.* If the program loops forever, every finite prefix is still fine, so
the definition counts it as safe — exactly as intended.

## A.3 Invariants: the key idea of the whole project

You cannot prove safety by "running the program for all inputs" — there are
usually infinitely many inputs, and for each input infinitely many steps.
Verification instead uses **induction**, and the vehicle of induction is an
**invariant**.

### A.3.1 A loop invariant, concretely

Consider:

```text
i := 0;
while (i < 10) {
  a[i] := 0;
  i := i + 1;
}
```

Suppose the array `a` has length 10. Why is `a[i] := 0` always in bounds?
Because every time we reach the assignment, `0 ≤ i < 10`. That statement is
true at that point:

- *initially* (we just set `i := 0`), and
- *after each loop body* (if it was true before the body, then after
  `i := i + 1` … careful: the assignment happens before the increment, so the
  interesting statement is really "`0 ≤ i < 10` holds whenever we are about to
  evaluate the condition or the assignment").

A statement that is true every time execution reaches a given point is an
**invariant of that point**. If `assert` statements guard risky operations,
then invariants are exactly what we need: an invariant that implies "`i` is in
bounds here" proves the array write is safe, *for every possible run*.

### A.3.2 The inductive invariant map

A real program has many points. A **certificate** in CertCore is a table
mapping every program point (and every *label*, see below) to an invariant
claim. The checker verifies three families of obligations:

1. **Initiation.** The invariant at the entry point is true of the initial
   state (all variables zero, arrays zero-filled).
2. **Inductiveness (edges).** If the invariant holds at point `p` and the
   program can step from `p` to `q`, then the invariant holds at `q` after
   that step. This is the induction step: it covers *every* possible step of
   the machine, including both branches of an `if` and the back edge of a
   loop.
3. **Safety.** At every point, the invariant implies the local hazard cannot
   occur — the divisor is non-zero, the index is in bounds, the arithmetic
   cannot overflow, the asserted condition is true.

If all three hold, a standard induction over the length of the run shows that
every reachable configuration satisfies its point's invariant, and therefore
every step is safe. That argument is the heart of the project, and — crucially
— in CertCore it is itself checked by a machine (see §A.6).

*(The appendix's §A.7 walks through all three obligations for a tiny program
by hand.)*

## A.4 Abstract interpretation in ten minutes

Invariants are the *goal*; **abstract interpretation** is a systematic way to
*find* them [Cousot & Cousot 1977; Nielson et al. 1999].

### A.4.1 The basic idea: compute over summaries instead of values

Imagine trying to prove the loop above safe by tracking exact values. After
one iteration `i` is 1, after two it is 2, … you would have to consider
infinitely many possibilities. Instead, track a *summary*: "`i` is some number
between 0 and 9". Formally:

- The **concrete domain** is the set of all possible states (each variable
  holds one specific 32-bit integer).
- The **abstract domain** is a set of summaries. In CertCore, a summary is an
  **interval** per variable and per array: "`x` is between `lo` and `hi`"
  (inclusive), possibly unbounded on either side, or **bottom** (⊥) meaning
  "no real state matches this — the point is unreachable".
- The **concretisation function** γ (gamma) turns a summary back into the set
  of concrete states it describes: γ("`x` ∈ [0,9]") = all states where `x`
  really is between 0 and 9.

### A.4.2 The four operations

To run the program "in the abstract", we replace each concrete operation with
an abstract counterpart:

- **Transfer.** Given a summary of the state *before* a statement, produce a
  summary of the state *after*. For `x := x + 1` with `x ∈ [0,8]`, the
  transfer yields `x ∈ [1,9]`. Crucially, the transfer must be **sound**: the
  abstract result must *contain* every concrete result that is possible. Being
  too wide is allowed (it is merely imprecise); being too narrow is a bug that
  breaks the proof.
- **Inclusion (`⊑`, pronounced "ble").** Is summary A more specific than
  summary B, i.e. is γ(A) a subset of γ(B)? The checker uses this to confirm
  that an invariant claim covers the state computed by the transfer.
- **Join (`⊔`).** The smallest summary that covers two summaries; used where
  two control-flow paths meet. For intervals it is the convex hull:
  `[1,3] ⊔ [7,9] = [1,9]`.
- **Widening (▽).** The join of "before" and "after" of a loop iteration often
  grows by one each time (`[0,0]`, `[0,1]`, `[0,2]`, …) and never stops. To
  guarantee the analysis *terminates*, widening deliberately jumps ahead to a
  coarser bound — for example, rounding up to a fixed ladder of thresholds
  `… -4, -1, 0, 1, 4, 16, 64, 1024 …`. Widening is allowed to lose precision;
  it must never lose soundness.

### A.4.3 Soundness versus completeness — the most important distinction in this report

- **Soundness**: *the abstract computation never misses a real behaviour.*
  Every concrete value is inside the abstract result. Soundness is what makes
  a verification trustworthy — it is the property CertCore proves in Lean.
- **Completeness**: *the abstract computation never says "no" when the real
  answer is "yes"* — i.e. it loses no precision.

Abstract interpretation is typically sound but **incomplete**: it can fail to
prove a safe program safe. A sound-but-useless analyzer would reject
everything (and thereby never make a mistake). CertCore's analyzer proves only
12 of the 30 safe benchmark programs — the other 18 are rejected, and among
those, 10 are *safe programs the analysis is not precise enough to certify*.
The report discusses this honesty in detail (§8, §9): the project guarantees
"never accept an unsafe program" (soundness), not "always accept safe ones"
(completeness).

A memorable analogy: **soundness = the alarm never fails to ring when there is
a fire; completeness = the alarm never rings when there is no fire.** A smoke
alarm optimises for soundness. CertCore does the same.

## A.5 Certificates and the producer/checker split

Running a modern static analyzer on a real program involves hundreds of
heuristics: which domain to use, when to widen, how many loop iterations to
unroll. That code is complex, and complex code has bugs. Do we have to trust
it with our safety guarantee? No — this is the idea behind **proof-carrying
code** [Necula 1997]:

- An untrusted **producer** (the analyzer) does the hard, heuristic work of
  *searching* for an invariant. It writes its answer down as a **certificate**
  — a data file saying "here is the invariant I claim holds at every point".
- A small, simple, trusted **checker** reads the certificate and *verifies*
  the three obligations of §A.3. It does no searching at all: every check is a
  mechanical comparison.

A useful analogy: the analyzer is a student solving a maths exam (hard,
error-prone); the checker is the marking scheme applied by a grader who never
solves the problems themselves — checking an answer is far easier than finding
one. A bug in the student wastes time but cannot produce a *wrongly accepted*
answer, because the grader re-checks everything. In CertCore, the checker is
only ~290 lines of Lean, and the entire trusted side is audited down to the
axioms it uses.

## A.6 Trusted computing bases, axioms, and `#print axioms`

A proof is only as good as the things it takes for granted. The **trusted
computing base (TCB)** is the set of components a system assumes are correct:
the theorem prover's kernel, the compiler, the parser, the operating system.
Everything else is allowed to be buggy without endangering the guarantee.

CertCore's TCB is deliberately small and is documented in
`docs/core/TCB.md`. It includes the Lean kernel (the program that checks
proofs), the pinned toolchain, the in-tree parser and compiler, the semantics,
the interval domain, the certificate decoder, and the checker itself. The
Haskell analyzer and the Python harness are **outside** the TCB.

To make the TCB honest, Lean can print the **axioms** a theorem depends on.
An axiom is a statement assumed without proof (e.g. Lean's `propext` —
propositional extensionality — and `Quot.sound`, two standard, benign
foundations of Lean's logic). CertCore's central theorem `check_sound`
depends on exactly those two axioms and nothing else:

```text
'CertCore.check_sound' depends on axioms: [propext, Quot.sound]
```

The audit also checks that no `sorry` (Lean's "pretend this is proved"
placeholder) or `Classical.choice` (a non-constructive choice principle)
appears. This is how the project makes the claim "the machine checked the
proof" concrete and independently re-runnable: anyone can run one command and
see the same list.

## A.7 A worked example, checked by hand

The report refers to `examples/golden.imp`:

```text
x := 4;             // point 0
y := 8 / x;         // point 1
assert (y == 2);    // point 2
```

The program is a straight line, so the analyzer can compute exact
intervals. The certificate (abbreviated) is:

```json
{
  "program_hash": "facbbead…98c47",
  "labels": {"kind": "flat", "size": 1, "scheme": "none"},
  "entry": {"point": 0, "label": 0, "state": {"kind": "itv",
            "vars": {"x": {"lo": 0, "hi": 0}, "y": {"lo": 0, "hi": 0}}}},
  "states": [
    {"point": 1, "label": 0, "state": {"kind": "itv",
     "vars": {"x": {"lo": 4, "hi": 4}, "y": {"lo": 0, "hi": 0}}}},
    {"point": 2, "label": 0, "state": {"kind": "itv",
     "vars": {"x": {"lo": 4, "hi": 4}, "y": {"lo": 2, "hi": 2}}}}
  ]
}
```

The checker verifies, in order:

1. **Shape.** The hash `facbbead…` equals SHA-256 of the canonical JSON
   encoding of the program (so this certificate cannot silently be replayed
   against a different program); the entry point is the program's entry; the
   states are well formed.
2. **Init.** The initial state is `x = 0, y = 0`. The entry state claims
   exactly that: `[0,0]` for both. Check passes.
3. **Edges.** Three edges exist:
   - `(0 → 1)` with effect `x := 4`. Transferring the entry state through the
     assignment gives `x ∈ [4,4], y ∈ [0,0]`, which is *included in* the
     claimed state at point 1 (`[4,4]`, `[0,0]`). Passes.
   - `(1 → 2)` with effect `y := 8 / x`. Interval division of exact
     singletons `[8,8] / [4,4]` yields `[2,2]`; the claim at point 2 is
     `x ∈ [4,4], y ∈ [2,2]`. Included. Passes.
   - `(2 → halt)` with effect `assert (y == 2)` — an assertion is an atomic
     edge; the claim at point 2 must entail the condition (see next).
4. **Safety.** At point 1, the expression `8 / x` must be safe: the claim
   `x ∈ [4,4]` proves the divisor is non-zero (and not the special
   `min / -1` case). At point 2, the assertion `y == 2` must be entailed by
   `y ∈ [2,2]` — it is. Passes.

The checker prints `accept`. Now mutate the certificate: change point 2's `y`
to `[3,3]`. The edge obligation `[2,2] ⊆ [3,3]` fails, and the checker prints
`reject: edge point=1 label=0` — the same mechanism that rejects a genuine
cheat rejects an innocent typo, because the checker never trusts the
certificate's claims; it recomputes and compares.

## A.8 Glossary

| Term | Meaning |
|---|---|
| Configuration | A snapshot of "where the program is" and "what memory holds" (`(point, state)`) |
| Stuck state | A configuration from which no legal step exists (e.g. division by zero) |
| Safety | "No run ever gets stuck" — a property about *all* possible executions |
| Termination | "Every run eventually stops" — a different property, not treated here |
| Invariant | A claim that is true at a program point every time execution reaches it |
| Certificate | A data file (JSON) carrying the analyzer's proposed invariant map |
| Abstract interpretation | Computing with summaries (intervals) instead of concrete values |
| γ (gamma) | Concretisation: which concrete states an abstract summary describes |
| Transfer | Abstract counterpart of a statement's effect |
| Join / widening | Ways to merge summaries so the analysis terminates |
| Soundness | The analysis never misses a real behaviour (never accepts unsafe) |
| Completeness | The analysis never rejects a genuinely safe program |
| TCB | Trusted computing base: everything a guarantee silently assumes correct |
| Axiom | A statement accepted without proof (Lean's `propext`, `Quot.sound` here) |
| `sorry` | Lean's placeholder for an unproved theorem — banned in the trusted tree |
