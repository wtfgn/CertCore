import CertCore.Semantics

/-!
# `CertCore.Instrumented` — label-instrumented step (M9.2)

The concrete machine is `CFG.step`. The instrumented machine carries a
branch-history label:

* a successful branch step pushes the branch outcome (`true` for the then edge,
  `false` for the else edge);
* every other successful step leaves the label unchanged;
* a failing step fails in both machines.

The label type is currently the unbounded history `List Bool`. M9.5 truncates it
to the requested depth; M9.1's finite `Flat K` carrier is the finite encoding used
by the labelled product.
-/

namespace CertCore

open CertCore.CFG

/-- Branch-history label. `true` is the then edge, `false` the else edge. -/
abbrev History := List Bool

/-- The label after one successful step from `(p, s)` with history `k`.

If `(p, s)` fails (for example `evalB` returns `none`), the label is irrelevant
because `stepSharp` returns `none`.
-/
def labelAfter (cfg : CFG) (p : Point) (s : State) (k : History) : History :=
  match cfg.instrAt p with
  | some (.branch b _ _) =>
      match evalB b s with
      | some true => true :: k
      | some false => false :: k
      | none => k
  | _ => k

/-- Deterministic finite routing for a flat branch-history width. -/
def nextLabel (width : Nat) (c : EdgeCmd) (l : Nat) : Nat :=
  match c with
  | .assume _ true => (2 * l + 1) % width
  | .assume _ false => (2 * l) % width
  | .atomic _ => l

theorem nextLabel_lt {width : Nat} (hw : 0 < width) (c : EdgeCmd) {l : Nat}
    (hl : l < width) : nextLabel width c l < width := by
  cases c with
  | atomic cmd => exact hl
  | assume b pol =>
      cases pol <;> exact Nat.mod_lt _ hw

/-- The finite encoding of a history: the newest outcome is the low bit. -/
def encodeHistory (width : Nat) : History → Nat
  | [] => 0
  | b :: bs => (2 * encodeHistory width bs + (if b then 1 else 0)) % width

theorem encodeHistory_labelAfter_branch_true {cfg : CFG} {p : Point} {s : State}
    {k : History} {width : Nat} {b : BExp} {t e : Point}
    (hi : cfg.instrAt p = some (.branch b t e))
    (h : evalB b s = some true) :
    encodeHistory width (labelAfter cfg p s k) =
      nextLabel width (.assume b true) (encodeHistory width k) := by
  simp [labelAfter, hi, h, nextLabel, encodeHistory]

theorem encodeHistory_labelAfter_branch_false {cfg : CFG} {p : Point} {s : State}
    {k : History} {width : Nat} {b : BExp} {t e : Point}
    (hi : cfg.instrAt p = some (.branch b t e))
    (h : evalB b s = some false) :
    encodeHistory width (labelAfter cfg p s k) =
      nextLabel width (.assume b false) (encodeHistory width k) := by
  simp [labelAfter, hi, h, nextLabel, encodeHistory]

theorem encodeHistory_labelAfter_atomic {cfg : CFG} {p : Point} {s : State}
    {k : History} {width : Nat} {cmd : AtomicCmd} {next : Point}
    (hi : cfg.instrAt p = some (.atomic cmd next)) :
    encodeHistory width (labelAfter cfg p s k) =
      nextLabel width (.atomic cmd) (encodeHistory width k) := by
  simp [labelAfter, hi, nextLabel]
/-- Instrumented step. -/
def stepSharp (cfg : CFG) (p : Point) (s : State) (k : History) :
    Option (Point × State × History) :=
  match step cfg p s with
  | none => none
  | some r => some (r.1, r.2, labelAfter cfg p s k)

/-- T9 projection: an instrumented success projects to an ordinary success. -/
theorem stepSharp_sound {cfg : CFG} {p : Point} {s : State} {k : History}
    {p' : Point} {s' : State} {k' : History}
    (h : stepSharp cfg p s k = some (p', s', k')) :
    step cfg p s = some (p', s') := by
  unfold stepSharp at h
  cases hs : step cfg p s with
  | none => simp [hs] at h
  | some r =>
      cases r with
      | mk q t =>
          simp only [hs] at h
          simp only [Option.some.injEq] at h
          cases h
          rfl

/-- T9 completeness: every ordinary success lifts to an instrumented success. -/
theorem stepSharp_complete {cfg : CFG} {p : Point} {s : State} {k : History}
    {p' : Point} {s' : State}
    (h : step cfg p s = some (p', s')) :
    stepSharp cfg p s k = some (p', s', labelAfter cfg p s k) := by
  simp [stepSharp, h]

/-- T9 error preservation: failure is the same in both machines. -/
theorem stepSharp_none_iff {cfg : CFG} {p : Point} {s : State} {k : History} :
    stepSharp cfg p s k = none ↔ step cfg p s = none := by
  unfold stepSharp
  cases step cfg p s <;> simp

/-- **T9 — label simulation.**

An instrumented step succeeds exactly when the ordinary step succeeds, with the
same successor configuration and with the label determined by `labelAfter`.
The projection and lift directions are the two halves of the iff. -/
theorem label_sim {cfg : CFG} {p : Point} {s : State} {k : History}
    {p' : Point} {s' : State} {k' : History} :
    stepSharp cfg p s k = some (p', s', k') ↔
      step cfg p s = some (p', s') ∧ k' = labelAfter cfg p s k := by
  constructor
  · intro h
    have hstep := stepSharp_sound h
    refine ⟨hstep, ?_⟩
    unfold stepSharp at h
    cases hs : step cfg p s with
    | none => simp [hs] at h
    | some r =>
        cases r with
        | mk q t =>
            simp only [hs] at h
            simp only [Option.some.injEq] at h
            cases h
            rfl
  · rintro ⟨hstep, rfl⟩
    exact stepSharp_complete hstep

/-- T9 error half, named for the simulation theorem. -/
theorem label_sim_none {cfg : CFG} {p : Point} {s : State} {k : History} :
    stepSharp cfg p s k = none ↔ step cfg p s = none :=
  stepSharp_none_iff

end CertCore
