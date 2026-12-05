# CertCore: Implementation and Results

**Project report (Part 2 of 2) — Implementation, Evaluation, Limitations, References**

*Continues [Part 1](CertCore-report.md). Background concepts are introduced in
[Appendix A](background-tutorial.md).*

---

## 6. Implementation deep dive

This section walks through the whole system in dependency order: machine
integers, semantics, compiler, abstract domain, checker, the soundness
theorem, labels, the untrusted analyzer, the decoder, and finally the trust
discipline that holds the boundary together. For each component: **what it
does, why it is shaped that way, and what it costs.**

### 6.1 The machine integers: making overflow visible

All values are 32-bit signed integers (`I32`): an `Int` with a proof that it
lies in `[-2³¹, 2³¹−1]`. The type has two arithmetic layers, kept deliberately
separate:

- **Checked arithmetic** (`add?`, `sub?`, `mul?`, `neg?`, `div?`) returns
  `some result` or `none` when the mathematical result does not fit (or, for
  division, when the divisor is zero or the single case `−2³¹ / −1`
  overflows). `none` is the language's **stuck state**.
- **Wrapping arithmetic** (`addWrap`, …) models what real hardware does
  (reduce modulo 2³²). A theorem `ofIntWrap_agrees` proves that whenever the
  checked operation succeeds, the wrap model agrees with it — so the *model of
  the error* and the *model of the machine* cannot silently drift apart.

Design choice: why not simply use wrapping arithmetic, like C? Because then
"overflow" would not be an *observable event* — the program would continue
with a wrong value, and there would be nothing for the safety property to
detect. Making overflow a stuck state is what turns "the sum didn't fit" into
a property the checker can prove absent. (The project models wrapping anyway,
so the checked model is provably a refinement of the machine, not an invention.)

### 6.2 The semantics: a definition of "safe" you can hold in your head

The semantics (`Semantics.lean`) is a small-step machine (§A.1):

- `eval` and `evalB` evaluate expressions and conditions to `Option`, with
  `none` exactly on the four hazards of §3.2. Division is truncating
  (`Int.tdiv`), pinned by tests (`(−7)/2 = −3`, not −4).
- `step (cfg, p, s)` fetches the instruction at point `p`, executes it, and
  returns the successor `(p', s')` — or `none` if the instruction's operation
  is stuck.
- `run n` performs at most `n` steps (the fuel device of §A.1.3).
- `Safe cfg s := ∀ n, run n cfg.entry s ≠ none` — the finite-prefix safety of
  §A.2. An infinite loop is safe by definition; the fuel quantifier makes the
  property provable by ordinary induction over `n`.

Three design decisions deserve emphasis, because each one removes a class of
subtle bugs:

1. **Conditions are strict.** `a && b` evaluates *both* operands, unlike C.
   If `&&` short-circuited, then whether `b`'s division-by-zero is reachable
   would depend on the value of `a` — a *conditional* safety obligation the
   checker's per-point obligations cannot express. Strictness keeps every
   obligation unconditional.
2. **Halting is a stutter.** Compilation adds a halt point holding
   `skip` that loops to itself. Reaching the end of the program is therefore a
   safe step, never `none` — `none` is *reserved* for the hazards, so a
   failing step can never be confused with a successful halt.
3. **Variables and arrays are total.** The environment is a total function
   `Var → I32` and memory a total `Arr → Array I32`; an undeclared array reads
   as empty, an unassigned variable as zero. The *frontend* rejects
   unbound names, but the *semantics* never gets stuck on a missing name —
   well-formedness is a check on the source, not a partiality in the meaning.

Determinism is theorem **T1**; the agreement of the three formulations of
safety is **T2** — both proved.

### 6.3 The compiler: from source to an edge machine, without trust in the plumbing

The checker does not reason over the source tree directly; it reasons over a
**control-flow graph (CFG)**: one instruction per program point — an atomic
action (`skip`, `x := e`, `a[i] := v`, `assert b`) with one successor, or a
branch with two. `Cmd.compile` threads continuations through the AST exactly
as a textbook compiler would: `a; b` compiles `a` with continuation "entry of
`b`", `while` compiles its body with continuation "the loop head", and so on.

Two safety rails make this compiler trustworthy:

- **Proof-carrying writes.** Every write goes through `place`, which takes a
  *proof* that the point index is inside the instruction array. An
  out-of-range write is not a representable call — the compiler cannot
  silently drop an instruction.
- **Proved well-formedness.** `Program.compile_wf` proves the compiled CFG has
  an in-range entry and that every successor of every instruction is inside
  the array. This is the hypothesis T5 needs: without it, a successful step
  could land on a missing instruction, and the next step would fail for a
  reason no certificate can discharge.

On the source side, `Program.checkWF` is a decidable frontend contract: points
dense and unique (`0 .. maxPoint`), `maxPoint < 65536`, fewer than 4096
arrays, each array length ≤ 2²⁰ and total declared cells ≤ 2²⁰, every
array reference declared, and every *read* variable assigned somewhere
(flow-insensitively — the comment in the source says plainly that a real
frontend can be stricter). `Program.safe` **includes** well-formedness, so a
malformed source program can never be certified safe: it has no meaning to be
safe about.

### 6.4 The interval domain: the one production abstract domain

The abstract states are **intervals**: each variable gets an interval, and
each array gets one interval summarising *every cell* of that array. An
interval is `⊥` (bottom, the empty set — no concrete state matches) or
`itv lo hi` with optional finite bounds (missing bound = unbounded), carrying
a proof that finite bounds are ordered; `⊤` is `(−∞, +∞)`. The module then
provides, with proofs:

- **γ (gamma) and inclusion `ble`.** `ble a b` decides "every concrete value
  described by `a` is described by `b`" — and the project proves both
  **soundness** *and* **completeness** of this decision procedure
  (`ble_complete`). The completeness proof needs two subtle endpoint cases:
  `[−2³¹, …]` and `[…, 2³¹−1]` must be recognised as equivalent to the
  unbounded sides, because *no concrete value lies outside them* — a detail
  that only matters when you insist `ble` never lies in *either* direction.
- **Join** is the convex hull; **meet** is intersection, normalising to `⊥`.
- **Transfer.** `+` and `−` are exact interval arithmetic *unless* computing
  a finite endpoint overflows, in which case the result collapses to `⊤`
  (sound, imprecise). `×` is always `⊤`; `/` is exact for singleton operands
  and `⊤` otherwise. Assignment updates one variable; a store sets the whole
  written array to `⊤` — the domain deliberately does not track array
  contents.
- **Guard refinement.** An `assume b` edge sharpens a variable from a
  single-variable comparison (`x < c` becomes `meet i (−∞, c−1]`, handling the
  `c = −2³¹` underflow case as `⊥`, and so on for all six operators and both
  polarities); conjunctions refine left-to-right; disjunctions refine nothing.
  Refinement is the mechanism that lets `while (x < 3) x := x+1` converge to
  the exact bound instead of drifting to `⊤`.
- **Entailment.** `entails a b` is the checker's safety decision: it runs a
  *guarded* three-valued evaluation of `b` over `a` and answers `true` only
  when **every** concrete state described by `a` provably evaluates `b` to
  `true` (not "false", and not "stuck"). It is conservative by design:
  comparisons of non-singleton intervals answer "unknown", and `×`, `/` and
  array reads are declined outright — those obligations are simply rejected,
  never accepted unsoundly.

Every one of these operations carries a soundness theorem (this is **T4**),
and the audit (below) shows they rest on nothing beyond the two standard
axioms.

### 6.5 The `CertDomain` interface: why the checker is generic

The checker never mentions intervals. It is parameterised by a structure
`CertDomain` with exactly the fields it needs, each paired with its contract:

| Field | Contract it must satisfy |
|---|---|
| `P` | a state invariant (for intervals: every array has its declared length) |
| `Abs`, `gamma` | abstract states and their concretisation |
| `ble`, `ble_sound` | inclusion test; if it returns `true`, inclusion holds |
| `top`, `top_sound` | `⊤` describes every state satisfying `P` |
| `isBot`, `isBot_sound` | emptiness test; `true` means the state describes nothing |
| `transfer`, `transfer_sound` | abstract effect of an edge; contains every real effect |
| `join`, `join_sound` | least upper bound contains both operands |
| `P_step` | `P` is preserved by every real edge step |
| `initOf`, `init_sound` | initial abstract state describes the real initial state |
| `entails`, `entails_sound` | safety test; `true` means the hazard is impossible |

This is the project's answer to extensibility: **a new domain (octagons,
polyhedra, …) is a new record, not a new checker.** The interface also
explains *why* there is no `⊥` field in the domain: the certificate's explicit
"unreachable" marker is represented as `Option Abs` outside the domain, because
a support-restricted `gamma` (only variables in the program's support are
constrained) would make an all-`⊥` state indistinguishable from an empty
support. "This point is unreachable" is a *certificate* fact, and the type
system encodes that.

### 6.6 The certificate: an invariant map on the wire

The certificate format (v1, `docs/specs/certificate-v1.md`) is deliberately
dumb data:

```json
{
  "format": "certcore/1",
  "program_hash": "facbbead…98c47",
  "domain": {"kind": "interval"},
  "labels": {"kind": "flat", "size": 1, "scheme": "none"},
  "entry": {"point": 0, "label": 0, "state": { … }},
  "states": [ {"point": 1, "label": 0, "state": { … }}, … ]
}
```

- **Sparse states.** The map is stored as a row-major array of
  `points × labels` cells; a missing cell means `⊤` (no information — and,
  crucially, the safety obligation at that point then forces the certificate
  to supply real information wherever a hazard lives), an explicit
  `{"kind":"bot"}` marker means "unreachable".
- **The hash binding.** `program_hash` is SHA-256 of the canonical JSON
  encoding of the program's AST (object keys sorted, no whitespace). The
  decoder refuses a certificate whose hash does not match the program it was
  checked against — so a certificate for program A cannot be replayed against
  program B, and the analyzer cannot misdescribe which program it analysed.
  The Lean and Haskell sides compute the same bytes, verified against NIST
  SHA-256 test vectors and by the byte-identical AST fixtures in the suite.
- **The halt row is empty**, and the entry key must not be repeated in
  `states` — the shape contract (`cert.wellFormed p`) checks labels are a
  power of two in `1..64`, the point count equals the compiled CFG's size, the
  entry point equals the program's entry, and the array has exactly
  `points × labels` cells.

The certificate carries **states, never edges**: the checker recomputes the
CFG and its edge list from the AST, so a hostile certificate cannot invent a
successor, omit a branch, or attach a hazard to the wrong point.

### 6.7 The checker: three obligation families and nothing else

`check D p cert` is a short, straight-line function:

1. `p.checkWF` — the source contract of §6.3 (else: reject as malformed).
2. `cert.wellFormed p` — the shape contract of §6.6 (else: reject).
3. **Init obligation.** For the entry label: `ble (D.initOf p) (entry state)`
   — the initial abstract state must be included in the claimed entry state.
   (Only the entry label is checked, because a run starts at exactly that
   label; other labels at the entry point are never the starting label.)
4. **Edge obligations.** For every edge `(p, cmd, q)` of the recomputed CFG
   and every label `l`: transfer the claimed state at `(p, l)` across `cmd`
   and require it to be *included in* the claimed state at `(q, l')`, where
   `l'` is the label the routing rule selects. A source marked `bot` is
   skipped (unreachable); a target marked `bot` is accepted **only** when the
   domain's `isBot` proves the transfer itself is empty — otherwise the
   certificate is rejected. This is the "bot-edge" mechanism: an infeasible
   branch may be closed off, but only with proof of emptiness, never as a
   free pass.
5. **Safety obligations.** For every point and label with a claimed state:
   `entails (claimed state) (instrSafe instr)`, where `instrSafe` is built
   *structurally* from the instruction — an `assert b` must entail `b`; an
   assignment must entail definedness of its expression (`+`/`−`/`×` must
   provably not overflow, via the clever trick of checking `e == e` is
   entailed, which is true exactly when `e` cannot get stuck); a branch needs
   its guard merely *defined* (either outcome is a legal step); a store needs
   `0 ≤ i < len a`.

The checker is ~290 lines and contains **no search**: every decision is a
single `ble` or `entails` call. A rejection is a typed value (which
obligation, at which point and label, expected vs. actual abstract state), not
a string — and that type is shared with the decoder's `malformed`,
`unsupportedDomain` and `hashMismatch` diagnostics.

### 6.8 T5 — the kernel theorem, and why its proof is believable

The central theorem (`Proofs.lean`):

```lean
theorem check_sound {D : CertDomain} {p : Program} {cert : Certificate D.Abs}
    (hP : D.P (State.init p)) (h : check D p cert = .ok ()) :
    Program.safe p
```

Read aloud: *if the domain's state invariant holds of the initial state, and
the checker accepts, then the program is well formed and safe.* (The `hP`
hypothesis is discharged for the interval instance by a theorem
`POn_init` — the initial state really does have the declared array lengths.)

The proof has four parts, each a small induction:

1. `check_parts` — decompose the acceptance into the five passing sub-checks.
2. `init_inv` — the init obligation plus `initOf_sound` puts the initial
   state inside the entry claim.
3. `step_progress` — from a state satisfying the claim at `(p, l)`: the
   safety obligation plus `entails_sound` yields a *real* successful step;
   the bridge theorem `step_edge` shows that step is one of the recomputed
   edges with the same effect; the edge obligation plus `transfer_sound` and
   `ble_sound` puts the successor state inside the successor claim (or, when
   the target is `bot`, `isBot_sound` proves that case impossible); `P_step`
   keeps the domain invariant alive.
4. `run_inv` — induction over the fuel `n` threads `step_progress` along any
   run, so **no run of any length ever gets stuck**.

Every ingredient is a field of the generic interface (§6.5) — which is exactly
why a new sound domain automatically extends the theorem. The proof depends on
`[propext, Quot.sound]` and nothing else (§6.12).

### 6.9 Labels: cheap path sensitivity, proved against the real machine

Merging paths loses precision. Consider the suite's `if-one` program:

```text
array a[1]; a[0] := 0; x := a[0];
if (x < 1) { x := 1; } else { x := 2; }
assert (x == 1 || x == 2);
```

After the store, the domain summarises the whole array with `⊤` (it
deliberately does not track array contents), so `x := a[0]` gives `x` the
interval `⊤`. The branches then narrow `x` to the singletons `[1,1]` and
`[2,2]`; at the merge the join is `[1,2]`. The program is safe — but the
checker *must* reject at this point, because the interval `[1,2]` cannot
*entail* the disjunction `x == 1 || x == 2`: an interval has no way to say
"1 or 2, but nothing in between". With labels, the two branch histories live
in separate cells: the then-history holds `x ∈ [1,1]` (which entails
`x == 1`), the else-history holds `x ∈ [2,2]` (which entails `x == 2`), and
each cell discharges its own side of the disjunction. `if-one` is accepted at
label width 2; the related `if-two-demo` needs width 4 to separate its four
path values. The fix is a finite **branch-history label**: each certificate
cell is `(point, label)`,
and a branch step routes to `nextLabel`: `(2·l + 1) mod width` on the true
edge, `(2·l) mod width` on the false edge, unchanged on atomic edges. The
width is the certificate's label count (1, 2, 4, …, 64).

Labels are integrated *semantically*, not bolted on: an instrumented machine
`stepSharp` carries the label through each step, and theorem **T9**
(`label_sim`) proves the instrumented step succeeds exactly when the real step
does, with the same successor and the label computed by `labelAfter` — plus
the error half (`label_sim_none`). The routing rule is likewise proved to stay
in range (`nextLabel_lt`). The project is scrupulous in calling the label
machinery **routing-only**: the M6 product combinator does build a real
`D × Flat(K)` product (with proved soundness, **T6**), and a label carrier
domain exists, but the production checker uses the routing rule directly, and
the *reduced* product (T7) is post-month.

### 6.10 The untrusted analyzer: a fixpoint engine that may be as clever as you like

The Haskell side (`haskell/`) mirrors the Lean AST, semantics, and transfer —
*hand-written* in a different language, which is the point: the boundary is
architectural. It contains:

- **A worklist fixpoint engine.** Start with the initial abstract state at the
  entry, propagate across edges with the interval transfer, and **join** at
  merges. Because join alone may not converge, edges whose target is *not
  later* than their source (i.e. loop back-edges, using the dense point
  ordering) are merged with **widen** instead — widening rounds bounds
  outward to a fixed ladder of thresholds `(−2³¹, −1024, −64, −16, −4, −1, 0,
  1, 4, 16, 64, 1024, 2³¹−1)`, which guarantees termination at the cost of
  precision. This is the textbook widening/narrowing pattern; the analyser is
  deliberately *not* a contribution in itself.
- **A label-aware variant** (`analyzeLabeled`) that keeps a separate map per
  `(point, label)` and routes with the same `nextLabel` rule the checker
  uses.
- **The certificate emitter**, which re-renders the canonical AST, hashes it
  (SHA-256, agreeing with the Lean side), and writes the sparse JSON: top
  states are omitted (missing = `⊤`), all-`bot` states become the explicit
  marker, variable keys sorted, `mem` in array order.
- **A repair loop** (`certcore-repair`): if the checker rejects, it rewrites
  every state to `⊤` and re-checks — a deliberate, documented fallback that
  can only *lose* precision, never gain unsoundness.

Self-tests pin the Haskell side against known answers: SHA-256 vectors,
transfer cases, CFG compilation, widening behaviour. The M5.7 differential
harness (`certcore transfer`) feeds the *same* interval cases to both the
Lean and Haskell transfer implementations and compares outputs, and the
frontier re-runs analyzer→checker end-to-end, so mirror drift shows up as a
rejection, never a false accept.

### 6.11 The decoder: adversarial input is the model, not an afterthought

The certificate bytes are untrusted, so the decoder (`CertDecode.lean`) is
**total**: every failure path is a typed `Diagnostic` — there is no `partial`
function, no exception, no unchecked indexing. It rejects: malformed JSON;
unknown or duplicate fields; duplicate keys; out-of-range points and labels;
states on the halt row; a repeated entry key; inverted interval bounds
(`lo > hi` is *malformed*, not silently `⊥` — a subtle choice that keeps the
wire format honest); bounds outside I32; unknown variables or array numbers;
non-`flat` labels; a non-interval domain; a `program_hash` that is not 64
lowercase hex characters or does not match the program. Theorem **T10**
(`decode_sound`) proves that a successful decode yields a structurally
well-formed certificate bound to the program's hash — the checker's
preconditions, established by construction. A 12-case adversarial test file
and the 10,000-mutation fuzzer (§7.4) exercise this boundary.

### 6.12 Trust discipline: the audit is a script, not a promise

`docs/core/TCB.md` lists every trusted component and every assumption
explicitly. The machine-checkable part of the discipline:

- **No `sorry`, no extra axioms.** The trusted tree is grepped for
  `sorry`/`axiom`/`opaque`/`unsafe`/`partial`; CI fails on any match. A
  theorem that cannot be finished does not merge — it is recorded in
  `known-gaps.md` instead.
- **The axiom audit.** `lake env lean lean/CertCore/Audit.lean` prints
  `#print axioms` for every load-bearing lemma. The gate
  (`bench/check_axiom_footprint.py`) requires `check_sound`, `run_sound`, and
  `runEdges_run` to be *exactly*:

  ```text
  'CertCore.check_sound' depends on axioms: [propext, Quot.sound]
  ```

  `propext` (propositional extensionality) and `Quot.sound` (quotients are
  sound) are the two standard, benign foundations Lean itself builds on;
  anything larger — `Classical.choice`, `sorryAx` — fails the gate.
- **Explicit residual assumptions.** The TCB names what the audit cannot see:
  the Lean kernel implements its logic correctly, the compiled binary matches
  the checked source, and the operating system and hardware behave. These are
  the honest, unavoidable assumptions of any such artifact, and they are
  written down rather than hidden.

---

## 7. Evaluation

### 7.1 The mechanical gates

Reproduced from a clean clone (`docs/release/M12/M12.4.md` documents the
procedure and environment):

| Gate | Result |
|---|---|
| `lake build` | 67 jobs, no warnings of concern |
| Lean tests (`lean/Tests/*.lean`, 40 files of `#guard`s and `example`s) | 40/40 |
| `sorry`/`axiom` grep in the trusted tree | zero matches |
| Axiom gate for `check_sound`, `run_sound`, `runEdges_run` | exactly `[propext, Quot.sound]` |
| Benchmark suite validator (`check_suite.py`) | 30 programs, 5 families, 22 safe / 8 unsafe, byte-canonical ASTs |
| Mutation fuzzer (10,000 cases, seed 2026) | 0 accepted, 0 crashes (1,600 semantic rejects, 8,400 malformed) |
| Mutation triage gate | 0 regression entries |
| End-to-end demo | 1.52 s (local), 1.39 s (clean clone) |

The test suite is worth reading as documentation: `Tests/Eval.lean` pins the
exact stuck cases (`i32Max + 1`, `−2³¹ − 1`, `46341 × 46341`, `10/0`,
`min/−1`, out-of-bounds reads); `Tests/Compile.lean` pins the accepted and
rejected source shapes; `Tests/Golden.lean` turns a *checked acceptance* into
the theorem `Program.safe` for a concrete program; `Tests/AdversarialDecode.lean`
walks 12 ways to corrupt a certificate and asserts each is rejected.

### 7.2 The benchmark suite: 30 programs, five families

`bench/suite/manifest.csv` records, for each of 30 programs: name, family,
**expected safety** (safe/unsafe — hand-reviewed, not produced by the
analyzer), and a target label depth. The families (6 each):

| Family | What it stresses |
|---|---|
| straight-line | arithmetic, overflow, division |
| loops | loops that need widening to converge |
| arrays | the classic bounds property |
| path-sensitive | programs where intervals alone provably fail and labels win |
| kernels | small realistic kernels (binary search, bubble sort, string copy, gcd) |

22 programs are semantically safe, 8 are unsafe; the unsafe ones are retained
deliberately — they test *rejection*, and they are never certified.

### 7.3 The frontier: what the analyzer can actually certify

`run_frontier.py` runs the full analyzer→checker pipeline for every program at
label depths 0, 1, 2 (widths 1, 2, 4): 90 configurations.

| Depth (labels) | Accepts / 22 safe | Median certificate bytes | Median check ms |
|---|---:|---:|---:|
| 0 (1) | 9 | 491 | 231 |
| 1 (2) | 10 | 650 | 229 |
| 2 (4) | 12 | 1168 | 228 |

Across all 90 rows: **31 accepts, 35 rejected-safe rows, 10 never-certified
safe programs, and zero accepted unsafe programs.** Headline honesty: 31
accepts is a count of *configurations*; the union covers **12 unique programs**
(`abs, arith-add, arith-sub, array-len, array-loop, const-assert, div-ok,
if-bot-arm, if-one, if-same-value, if-two-demo, max`). Eighteen programs are
never certified: the 8 unsafe ones (correct) plus 10 safe ones the analysis is
too imprecise to prove.

The failure analysis (`analyze_failures.py`) attributes the 35 rejected-safe
rows: **21 to loop widening** (the threshold ladder overshoots the bound the
safety condition needs), **8 to array-content loss** (a store sets the array
interval to `⊤`), **3 to branch joins**, **3 to loop multiplication/division
precision**. Two findings stand out:

1. **Depth is path sensitivity, not general precision.** Deeper labels buy
   exactly the branch-sensitive programs (`if-one`, `if-two-demo` appear only
   at greater depth) and do nothing for the loop/array cases — their
   bottleneck is widening and array-content loss, not the partition. The
   paper's phrasing is right: a routing dimension can only help when the
   branch outcome *is* the reason the plain interval lost the proof.
2. **The bot-edge mechanism is measurable.** Accepting infeasible
   label-specific branches only when the transfer is *proved* empty lifted
   the frontier from 24 to 31 accepts — precision recovered at the checker
   boundary without weakening the proof (it flows through `isBot_sound` in
   T5).

Checker time is roughly flat across depths (≈ 228–231 ms, dominated by
process startup) while certificate size grows about 2.4× from depth 0 to 2 —
the honest cost of path sensitivity on the wire. Timings are single-run and
so are reported as *shape*, not statistics.

### 7.4 Mutation fuzzing: hardening the boundary

`fuzz_certs.py` takes the accepted golden certificate, applies 25 mutation
strategies (hash corruption, format/domain/labels tampering, entry
point/label edits, a whole-state `bot`, corrupted and inverted variable
bounds, unknown variables, injected `mem` fields, duplicate states, bogus
kind tags, truncated/extra JSON, duplicated fields, `null`, `{}`), and checks
all 10,000 through the single-process `check-batch` command:

```text
ok: 10000 mutations, 0 accepts, 1600 rejects, 8400 malformed (seed 2026)
```

**0 accepted, 0 crashes.** What this does and does not mean is stated in the
project's own documentation and repeated here: the distribution is
malformed-heavy (8,400 cases never reach the semantic checker), so the result
is evidence about the *decoder boundary*, not a coverage metric for the
semantic core — it is a robustness gate, not a proof over all malformed
inputs.

### 7.5 Performance notes

The `certcore-bench` microbenchmark exercises `ble`/`bleAbs` on
bot/singleton/top/wide intervals at runtime (so the comparison cannot be
constant-folded — an earlier ~1.1 ns constant-input benchmark was declared
invalid and retired). Inlining the inclusion helpers improved the dynamic
path by ~10% (interval) and ~3% (abstract state), at no proof cost. The
project explicitly did *not* port `I32` to `UInt64` for speed — the dynamic
path was judged fast enough, and the port would touch the whole arithmetic
proof stack.

### 7.6 Reproducibility

Everything above is produced by committed scripts under `bench/` reading
committed manifests; the checked-in CSVs/SVGs are enough to re-run the
failure analysis and plot without re-running the analyzer. `M12.4.md` records
a clean-clone run (Lean build, Haskell build and self-test, suite, axiom
gate, triage, fuzz, frontier, G2 self-tests, demo) at the release commit.
The paper draft (`docs/paper/paper-draft.md`) is the 8-page condensation of
this report.

---

## 8. Limitations and threats to validity

The project's strongest habit is stating its limits first. The full list:

- **Soundness without completeness.** T8 (`encode_accepts`) is post-month:
  there is no invariant *encoder* and no proof that a valid invariant gets
  accepted. The checker can, in principle, reject everything; in practice it
  rejects 10 of 22 safe programs. This is the central limitation of the
  artifact.
- **12/30, not 25/30.** The original definition-of-done asked for ≥25/30
  certified programs; the measured artifact certifies 12 unique programs and
  the project reports the gap rather than redefining the benchmark
  post hoc (the amendment is recorded in `docs/release/M12-DoD.md`).
- **T7 (reduced product) is post-month**, and **C3 is routing-only**: labels
  are bookkeeping/routing, not a production `D × Flat(K)` product path.
- **The domain is interval-only.** Product soundness is generic (T6), but no
  second safety-proving domain is evaluated; octagons are post-month.
- **Conservative entailment.** `×`, `/`, and array reads are declined by
  `entails`, and arithmetic transfer collapses to `⊤` on endpoint overflow —
  precision losses, never unsoundness.
- **The language is small.** No floats, pointers, procedures, or concurrency;
  `&&`/`||` are strict, not C-like. External validity is therefore bounded by
  construction — claims about "abstract interpretation in general" would be
  too strong.
- **Semantic expectations are manual.** The 22/8 safe/unsafe split was
  human-reviewed, not oracle-checked; a misclassified program would shift the
  frontier.
- **Fuzzing is distribution-bound** (8,400/10,000 malformed; only 1,600
  semantic); timings are single-run with no confidence intervals; the paper is
  not venue-formatted.
- **No counterexample certificates.** The checker says "not certified", never
  "here is an input that crashes" — certificates of unsafety are out of
  scope.
- **The Haskell mirror is trusted only by testing.** It hand-mirrors the Lean
  semantics; the differential tests and the frontier reduce drift risk, but
  the mirror is not proved correct. The architecture makes this acceptable:
  drift causes rejection, never a false accept.

---

## 9. Conclusion and future work

CertCore demonstrates a small, legible instance of an old and powerful idea:
**the search for a proof is untrusted; the check of a proof is trusted and
tiny.** The project contributes (a) a generic `CertDomain`-parameterised
checker with a machine-checked soundness theorem whose axiom footprint is
exactly `[propext, Quot.sound]`; (b) a total, hash-bound, adversarial-input
decoder (T10); (c) a proved label simulation (T9) that makes finite
path-sensitivity a first-class dimension; (d) an untrusted analyzer in a
different language; and (e) a measured, reproducible frontier — 31/90
configurations, 12/30 unique programs, 0 unsafe accepts, 10,000 fuzzed
mutations with 0 accepts and 0 crashes — reported with its gaps intact.

The post-month queue is equally concrete: an invariant encoder and its
completeness proof (T8); a relational or array-content domain to attack the
widening and content-loss failures; the reduced product (T7); and a port of
the *kernel shape* to a domain where Imp-level semantics is actually
sufficient — eBPF-style verifiers and bounded embedded kernels are the
natural candidates. The artifact is best read not as a finished analyzer but
as a **reusable trust boundary with its receipts attached**.

---

## References

1. C. A. R. Hoare. An axiomatic basis for computer programming.
   *Communications of the ACM*, 12(10):576–580, 1969.
2. G. D. Plotkin. A structural approach to operational semantics.
   Technical Report DAIMI FN-19, Aarhus University, 1981.
3. P. Cousot and R. Cousot. Abstract interpretation: a unified lattice model
   for static analysis of programs by construction or approximation of
   fixpoints. *POPL 1977*, pp. 238–252.
4. F. Nielson, H. R. Nielson, and C. Hankin. *Principles of Program
   Analysis*. Springer, 1999.
5. G. C. Necula. Proof-carrying code. *POPL 1997*, pp. 106–119.
6. G. C. Necula and P. Lee. The design and implementation of a certifying
   compiler. *PLDI 1998*, pp. 333–344.
7. A. W. Appel and A. P. Felty. A semantic model of types and machine
   instructions for proof-carrying code. *POPL 2000*, pp. 243–253.
8. A. Pnueli, M. Siegel, and E. Singerman. Translation validation.
   *TACAS 1998*, pp. 151–166.
9. X. Leroy. Formal verification of a realistic compiler. *Communications of
   the ACM*, 52(7):107–115, 2009.
10. F. Besson, T. Jensen, and D. Pichardie. Proof-carrying code from
    certified abstract interpretation and fixpoint compression.
    *Theoretical Computer Science*, 364(3):273–291, 2006.
11. J.-H. Jourdan, V. Laporte, S. Blazy, X. Leroy, and D. Pichardie. A
    formally-verified C static analyzer. *POPL 2015*, pp. 247–259.
12. A. Fouilhé, D. Monniaux, and M. Périn. Efficient generation of
    correctness certificates for the abstract domain of polyhedra.
    *SAS 2013*, pp. 345–365.
13. L. Mauborgne and X. Rival. Trace partitioning in abstract interpretation
    based static analyzers. *ESOP 2005*, pp. 5–20.
14. P. Cousot, R. Cousot, J. Feret, L. Mauborgne, A. Miné, D. Monniaux, and
    X. Rival. The Astrée analyzer. *ESOP 2005*, pp. 21–30.
15. B. Ekici, A. Mebsout, C. Tinelli, C. Keller, G. Katz, A. Reynolds, and
    C. Barrett. SMTCoq: A plug-in for integrating SMT solvers into Coq.
    *CAV 2017*, pp. 126–133.
16. N. P. Lopes, J. Lee, C.-K. Hur, Z. Liu, and J. Regehr. Alive2: bounded
    translation validation for LLVM. *PLDI 2021*, pp. 65–79.
17. C. Pulte, D. C. Makwana, T. Sewell, K. Memarian, P. Sewell, and
    N. Krishnaswami. CN: Verifying systems C code with separation-logic
    refinement types. *POPL 2023*, pp. 1149–1173.
18. R. M. McConnell, K. Mehlhorn, S. Näher, and P. Schweitzer. Certifying
    algorithms. *Computer Science Review*, 5(2):119–161, 2011.
19. L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming
    language. *CADE 2021*, pp. 625–635.
