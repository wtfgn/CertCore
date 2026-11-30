import CertCore.CertJson
import CertCore.AstJson
import CertCore.Check

/-!
# `CertCore.CertDecode` — trusted

The **total** v1 certificate decoder (M4.2). Every failure is a
`Diagnostic.malformed` (or `unsupportedDomain`); there is no `partial`, no
exception, and no unchecked indexing into the certificate arrays.

The decoder also enforces the format's structural rules that the M3 checker
relies on: exact fields, no duplicate keys, label/point ranges, no halt-row
states, no entry-key duplicate, interval bounds, known variables/arrays, and
the optional `mem` map.
-/

namespace CertCore

namespace CertDecode

abbrev Result (α : Type) := Except (Diagnostic Interval.Abs) α

def bad {α : Type} (detail : String) : Result α :=
  .error (Diagnostic.malformed detail)

def strBytes (s : String) : List UInt8 := s.toUTF8.toList

def bytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => a.toNat == b.toNat && bytesEq as bs
  | _, _ => false

def strEq (a b : String) : Bool := bytesEq (strBytes a) (strBytes b)

def strMem (x : String) (xs : List String) : Bool := xs.any (strEq x)

def dedupStrs : List String → List String
  | [] => []
  | x :: xs => if strMem x xs then dedupStrs xs else x :: dedupStrs xs

/-- A program's variables, in a form the decoder can test for membership. -/
def programVars (p : Program) : List Var :=
  dedupStrs (p.body.readVars ++ p.body.assignedVars)

def field? (fs : List (String × JValue)) (k : String) : Option JValue :=
  (List.find? (α := String × JValue) (fun p => strEq p.1 k) fs).map (fun p => p.2)

def exactFields (fs : List (String × JValue)) (names : List String) : Bool :=
  (((dedupStrs (fs.map (fun (p : String × JValue) => p.1)))).length == fs.length) &&
  (fs.length == names.length) &&
  names.all (fun n => fs.any (fun (p : String × JValue) => strEq p.1 n))

def asObject? : JValue → Option (List (String × JValue))
  | .object fs => some fs
  | _ => none

def decodeStringField (fs : List (String × JValue)) (k : String) : Result String :=
  match field? fs k with
  | some (.string s) => .ok s
  | _ => bad s!"missing or non-string field {k}"

def decodeNatField (fs : List (String × JValue)) (k : String) : Result Nat :=
  match field? fs k with
  | some (.int n) =>
      if 0 ≤ n then .ok n.toNat else bad s!"negative integer in {k}"
  | _ => bad s!"missing or non-integer field {k}"

def decodeBound : JValue → Result (Option I32)
  | .null => .ok none
  | .int n =>
      match I32.ofInt? n with
      | some i => .ok (some i)
      | none => bad "interval bound is outside I32"
  | _ => bad "interval bound is not an integer or null"

/-- Decode an interval literal. `{lo:null,hi:null}` is the explicit `top`, which
v1 forbids (top is omission); inverted finite bounds are malformed, not bot. -/
def decodeInterval (j : JValue) : Result Interval :=
  match asObject? j with
  | none => bad "interval is not an object"
  | some fs =>
      if exactFields fs ["lo", "hi"] then
        match decodeBound ((field? fs "lo").getD .null),
            decodeBound ((field? fs "hi").getD .null) with
        | Except.ok lo, Except.ok hi =>
            if lo.isNone && hi.isNone then
              bad "explicit top interval"
            else
              match Interval.ofBounds? lo hi with
              | some i => .ok i
              | none => bad "inverted interval bounds"
        | .error e, _ => .error e
        | _, .error e => .error e
      else
        bad "interval must have exactly lo and hi"

def parseArrKey (s : String) : Option Nat :=
  match JValue.parseNat s.toUTF8.toList with
  | some (n, []) => some n
  | _ => none

def isLowerHex (c : UInt8) : Bool :=
  decide (48 ≤ c.toNat ∧ c.toNat ≤ 57) ||
  decide (97 ≤ c.toNat ∧ c.toNat ≤ 102)

def isHash64 (s : String) : Bool :=
  (strBytes s).length == 64 && (strBytes s).all isLowerHex

def isPow2Size (n : Nat) : Bool :=
  n == 2 || n == 4 || n == 8 || n == 16 || n == 32 || n == 64

/-- Decode the `vars` map. Unknown variables and duplicates are rejected; values
are interval literals (top omission applies). -/
def decodeVars (p : Program) : List (String × JValue) → Result (List (String × Interval))
  | [] => .ok []
  | (k, v) :: rest =>
      if !strMem k (programVars p) then
        bad s!"unknown variable {k}"
      else
        match decodeInterval v with
        | .error e => .error e
        | .ok i =>
            match decodeVars p rest with
            | .ok xs => .ok ((k, i) :: xs)
            | .error e => .error e

/-- Decode the optional `mem` map. Keys are decimal array numbers. -/
def decodeMem (p : Program) : List (String × JValue) → Result (List (Nat × Interval))
  | [] => .ok []
  | (k, v) :: rest =>
      match parseArrKey k with
      | none => bad s!"non-decimal array key {k}"
      | some a =>
          if a ≥ p.arrays.size then
            bad s!"unknown array number {a}"
          else
            match decodeInterval v with
            | .error e => .error e
            | .ok i =>
                match decodeMem p rest with
                | .ok xs => .ok ((a, i) :: xs)
                | .error e => .error e

def buildAbs (vars : List (String × Interval)) (mem : List (Nat × Interval)) :
    Interval.Abs :=
  { vars := fun x =>
      match List.find? (α := String × Interval) (fun p => strEq p.1 x) vars with
      | some p => p.2
      | none => Interval.top,
    mem := fun a =>
      match List.find? (α := Nat × Interval) (fun p => p.1 == a) mem with
      | some p => p.2
      | none => Interval.top }

def decodeVarsObject (p : Program) (j : JValue) : Result (List (String × Interval)) :=
  match asObject? j with
  | none => bad "vars is not an object"
  | some fs =>
      if (dedupStrs (fs.map (fun p => p.1))).length == fs.length then
        decodeVars p fs
      else
        bad "duplicate variable key"

def decodeMemObject (p : Program) (j : JValue) : Result (List (Nat × Interval)) :=
  match asObject? j with
  | none => bad "mem is not an object"
  | some fs =>
      if (dedupStrs (fs.map (fun p => p.1))).length == fs.length then
        decodeMem p fs
      else
        bad "duplicate array key"

/-- Decode one state. `bot` has exactly one field; `itv` has `vars` and optional
`mem`; unknown fields are rejected. -/
def decodeState (p : Program) (j : JValue) : Result (Option Interval.Abs) :=
  match asObject? j with
  | none => bad "state is not an object"
  | some fs =>
      match decodeStringField fs "kind" with
      | .error e => .error e
      | .ok kind =>
          if strEq kind "bot" then
            if exactFields fs ["kind"] then .ok none
            else bad "bot state carries extra fields"
          else if strEq kind "itv" then
            if exactFields fs ["kind", "vars"] then
              match field? fs "vars" with
              | none => bad "itv state has no vars"
              | some vj =>
                  match decodeVarsObject p vj with
                  | .error e => .error e
                  | .ok vars =>
                      .ok (some (buildAbs vars []))
            else if exactFields fs ["kind", "vars", "mem"] then
              match field? fs "vars", field? fs "mem" with
              | some vj, some mj =>
                  match decodeVarsObject p vj with
                  | .error e => .error e
                  | .ok vars =>
                      match decodeMemObject p mj with
                      | .error e => .error e
                      | .ok mem => .ok (some (buildAbs vars mem))
              | _, _ => bad "itv state has no vars/mem"
            else
              bad "itv state fields must be kind, vars, optional mem"
          else
            bad "unknown state kind"

def decodePointState (p : Program) (labels : Nat) (j : JValue) :
    Result (StateAt Interval.Abs) :=
  match asObject? j with
  | none => bad "point state is not an object"
  | some fs =>
      if exactFields fs ["point", "label", "state"] then
        match decodeNatField fs "point", decodeNatField fs "label" with
        | .ok pt, .ok lb =>
            if lb ≥ labels then
              bad "label out of range"
            else
              match field? fs "state" with
              | none => bad "missing state"
              | some sj =>
                  match decodeState p sj with
                  | .error e => .error e
                  | .ok st => .ok { point := pt, label := lb, state := st }
        | .error e, _ => .error e
        | _, .error e => .error e
      else
        bad "point state fields must be point, label, state"

/-- Decode the states array into the row-major map, rejecting duplicate keys,
out-of-range points/labels, the entry key, and halt-row states. -/
def decodeStatesAux (p : Program) (points labels : Nat)
    (entryPoint entryLabel : Point) (arr : Array (Option (Option Interval.Abs)))
    (seen : Array Bool) : List JValue →
    Result (Array (Option (Option Interval.Abs)))
  | [] => .ok arr
  | j :: rest =>
      match decodePointState p labels j with
      | .error e => .error e
      | .ok s =>
          if s.point ≥ points then
            bad "point out of range"
          else if s.point = points - 1 then
            bad "halt point carries a certificate state"
          else if s.point = entryPoint ∧ s.label = entryLabel then
            bad "entry key repeated in states"
          else
            let idx := s.point * labels + s.label
            if seen[idx]? = some true then
              bad "duplicate state key"
            else
              decodeStatesAux p points labels entryPoint entryLabel
                (arr.set! idx (some s.state)) (seen.set! idx true) rest

def decodeStates (p : Program) (points labels : Nat)
    (entryPoint entryLabel : Point) (j : JValue) :
    Result (Array (Option (Option Interval.Abs))) :=
  match j with
  | .array xs =>
      let arr := Array.replicate (points * labels) none
      let seen := Array.replicate (points * labels) false
      decodeStatesAux p points labels entryPoint entryLabel arr seen xs
  | _ => bad "states is not an array"

/-- Decode the `labels` descriptor. v1 allows the flat none scheme and exact
branch-history depths; M9.5 admits 1 (none) or 2..64 (branch). -/
def decodeLabels (j : JValue) : Result Nat :=
  match asObject? j with
  | none => bad "labels is not an object"
  | some fs =>
      if exactFields fs ["kind", "size", "scheme"] then
        match decodeStringField fs "kind", decodeNatField fs "size",
            decodeStringField fs "scheme" with
        | .ok kind, .ok size, .ok scheme =>
            if !strEq kind "flat" then
              bad "labels.kind must be flat"
            else if size < 1 || size > 64 then
              bad "labels.size out of range"
            else if size = 1 then
              if strEq scheme "none" then .ok 1
              else bad "scheme must be none for size 1"
            else
              if isPow2Size size && strEq scheme "branch-history" then .ok size
              else bad "scheme must be branch-history and size a power of two for size > 1"
        | .error e, _, _ => .error e
        | _, .error e, _ => .error e
        | _, _, .error e => .error e
      else
        bad "labels fields must be kind, size, scheme"

def decodeDomain (j : JValue) : Result Unit :=
  match asObject? j with
  | none => bad "domain is not an object"
  | some fs =>
      if exactFields fs ["kind"] then
        match decodeStringField fs "kind" with
        | .ok kind =>
            if strEq kind "interval" then .ok ()
            else .error (Diagnostic.unsupportedDomain "unsupported domain")
        | .error e => .error e
      else
        bad "domain fields must be kind"

/-- Decode a complete certificate against the program it names. -/
def decodeValue (p : Program) (j : JValue) : Result (Certificate Interval.Abs) :=
  match asObject? j with
  | none => bad "certificate is not an object"
  | some fs =>
      if !exactFields fs ["format", "program_hash", "domain", "labels",
          "entry", "states"] then
        bad "certificate fields must be format, program_hash, domain, labels, entry, states"
      else
        match decodeStringField fs "format" with
        | .error e => .error e
        | .ok fmt =>
            if strEq fmt "certcore/1" then
              match decodeStringField fs "program_hash" with
              | .error e => .error e
              | .ok hash =>
                  if !isHash64 hash then
                    bad "program_hash must be 64 lowercase hex characters"
                  else
                    match field? fs "domain", field? fs "labels" with
                    | some dj, some lj =>
                        match decodeDomain dj with
                        | .error e => .error e
                        | .ok () =>
                            match decodeLabels lj with
                            | .error e => .error e
                            | .ok labels =>
                                let points := (Program.compile p).instrs.size
                                match field? fs "entry", field? fs "states" with
                                | some ej, some sj =>
                                    match decodePointState p labels ej with
                                    | .error e => .error e
                                    | .ok entry =>
                                        if entry.point ≠ p.entry then
                                          bad "entry point is not the program entry"
                                        else
                                          match decodeStates p points labels
                                              entry.point entry.label sj with
                                          | .error e => .error e
                                          | .ok states =>
                                              .ok
                                                { labels := labels,
                                                  points := points,
                                                  programHash := hash,
                                                  entry := entry,
                                                  states := states }
                                | _, _ => bad "missing entry/states"
                    | _, _ => bad "missing domain/labels"
            else bad "unsupported certificate format"
def WellFormedCert (p : Program) (c : Certificate Interval.Abs) : Prop :=
  c.wellFormed p = true ∧ strEq c.programHash (AstJson.programHash p) = true

/-- The parsing/validation core; `decode` adds the hash and shape gates. -/
def decodeCore (p : Program) (s : String) : Result (Certificate Interval.Abs) :=
  match JValue.parse s with
  | none => bad "malformed JSON"
  | some j => decodeValue p j

def finish (p : Program) (c : Certificate Interval.Abs) :
    Result (Certificate Interval.Abs) :=
  if strEq c.programHash (AstJson.programHash p) then
    if c.wellFormed p then .ok c else bad "decoded certificate shape"
  else
    .error (Diagnostic.hashMismatch "program_hash does not match the program")

/-- Decode certificate bytes. Any parse or validation failure is a typed
`Diagnostic`; this function is total. The final gates bind the hash to the
program and make the output acceptable to the M3 checker. -/
def decode (p : Program) (s : String) : Result (Certificate Interval.Abs) :=
  match decodeCore p s with
  | .error e => .error e
  | .ok c => finish p c

/-- T10: decoder soundness. A successful decode yields a structurally well-formed
certificate bound to the program hash. -/
theorem decode_sound (p : Program) (s : String) (c : Certificate Interval.Abs)
    (h : decode p s = .ok c) : WellFormedCert p c := by
  unfold decode at h
  cases hcore : decodeCore p s with
  | error e =>
      rw [hcore] at h
      cases h
  | ok c' =>
      simp only [hcore] at h
      unfold finish at h
      by_cases hhash : strEq c'.programHash (AstJson.programHash p) = true
      case pos =>
        rw [ite_eq_left hhash] at h
        by_cases hwf : c'.wellFormed p = true
        case pos =>
          rw [ite_eq_left hwf] at h
          cases h
          exact And.intro hwf hhash
        case neg =>
          rw [ite_eq_right hwf] at h
          unfold bad at h
          cases h
      case neg =>
        rw [ite_eq_right hhash] at h
        cases h