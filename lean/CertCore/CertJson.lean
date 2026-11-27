import CertCore.Cert
import CertCore.Json
import CertCore.Domain.IntervalArrays

/-!
# `CertCore.CertJson` — trusted

The Lean-side **encoder** for certificate format v1 (M4.1). The real emitter is
the Haskell analyzer; this encoder exists so the decoder/round-trip/CLI tests can
construct canonical bytes from the M3 certificate type.

Choice recorded here: v1 keeps `certcore/1` and treats `mem` as the optional
extension described in `certificate-v1.md` §5.1. The decoder (M4.2) accepts a
state without `mem` and rejects unknown fields; no version bump is needed.

Canonical choices:

* top-level fields are emitted in v1 order;
* variable keys are sorted ascending;
* `mem` keys are emitted in array-number order;
* states are emitted in ascending `(point,label)` order, entry excluded;
* an interval equal to `top` is omitted; an `Abs` with any `bot` variable/array
  is emitted as the whole-state `bot` marker (empty is not an interval encoding).
-/

namespace CertCore

namespace CertJson

/-- Insert a variable name into a sorted list. -/
def insertVar (x : Var) : List Var → List Var
  | [] => [x]
  | y :: ys =>
      match String.compare x y with
      | .lt => x :: y :: ys
      | _ => y :: insertVar x ys

/-- Program variables in ascending string order, without duplicates. -/
def programVars (p : Program) : List Var :=
  let xs := (p.body.readVars ++ p.body.assignedVars).eraseDups
  xs.foldr insertVar []

def intJson (n : Nat) : JValue := .int (Int.ofNat n)

def boundJson : Option I32 → JValue
  | none => .null
  | some n => .int n.val

def isTop : Interval → Bool
  | .itv none none _ => true
  | _ => false

def isBot : Interval → Bool
  | .bot => true
  | _ => false

/-- A non-bot interval. `top` is omitted by callers, never encoded here. -/
def intervalJson (i : Interval) : JValue :=
  match i with
  | .bot => .object [("kind", .string "bot")]
  | .itv lo hi _ =>
      .object [("lo", boundJson lo), ("hi", boundJson hi)]

/-- Is any declared variable/array interval `bot`? Such an abstract state has an
empty concretisation and is encoded by the whole-state `bot` marker. -/
def hasBot (p : Program) (a : Interval.Abs) : Bool :=
  (programVars p).any (fun x => isBot (a.vars x)) ||
  (List.range p.arrays.size).any (fun i => isBot (a.mem i))

def varsFields (p : Program) (a : Interval.Abs) : List (String × JValue) :=
  (programVars p).filterMap (fun x =>
    if isTop (a.vars x) then none
    else some (x, intervalJson (a.vars x)))

def memFields (p : Program) (a : Interval.Abs) : List (String × JValue) :=
  (List.range p.arrays.size).filterMap (fun i =>
    if isTop (a.mem i) then none
    else some (toString i, intervalJson (a.mem i)))

/-- Encode one abstract state. `none` and any all-bot `Abs` are the v1 bot
marker; a non-bot state omits top components and emits `mem` only when nonempty. -/
def stateJson (p : Program) : Option Interval.Abs → JValue
  | none => .object [("kind", .string "bot")]
  | some a =>
      if hasBot p a then
        .object [("kind", .string "bot")]
      else
        let vf := varsFields p a
        let mf := memFields p a
        if mf.isEmpty then
          .object [("kind", .string "itv"), ("vars", .object vf)]
        else
          .object [("kind", .string "itv"), ("vars", .object vf),
            ("mem", .object mf)]

def pointStateJson (p : Program) (s : StateAt Interval.Abs) : JValue :=
  .object [("point", intJson s.point), ("label", intJson s.label),
    ("state", stateJson p s.state)]

/-- All present cells, in ascending `(point,label)` order. -/
def statesJson (p : Program) (c : Certificate Interval.Abs) : JValue :=
  .array <|
    (List.range c.points).flatMap (fun pt =>
      (List.range c.labels).filterMap (fun l =>
        match c.cellAt pt l with
        | none => none
        | some st => some (pointStateJson p { point := pt, label := l, state := st })))

def labelsJson (c : Certificate Interval.Abs) : JValue :=
  .object [("kind", .string "flat"), ("size", intJson c.labels),
    ("scheme", .string (if c.labels = 1 then "none" else "branch-history"))]

/-- Encode a certificate. The program supplies the variable and array names; the
certificate supplies `programHash` (set by the M4.2 decoder/CLI). -/
def encode (p : Program) (c : Certificate Interval.Abs) : JValue :=
  .object
    [ ("format", .string "certcore/1"),
      ("program_hash", .string c.programHash),
      ("domain", .object [("kind", .string "interval")]),
      ("labels", labelsJson c),
      ("entry", pointStateJson p c.entry),
      ("states", statesJson p c) ]

end CertJson

end CertCore
