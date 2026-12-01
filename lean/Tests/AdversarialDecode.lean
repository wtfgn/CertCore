import CertCore.AstJson
import CertCore.CertDecode
import CertCore.CertJson
import CertCore.Domain.IntervalInstance

/-!
# Adversarial certificate-decoder tests (M11.2)

Run with:

    lake env lean lean/Tests/AdversarialDecode.lean

These cases target resource-exhaustion / shape attacks: huge label counts,
negative sizes, huge or negative points, duplicate keys, non-array states,
unknown arrays and duplicate variables. The certificate format has no
reference graph, so "cyclic references" reduce to nested/incorrect JSON, which
the decoder rejects as a non-object/non-array.
-/

open CertCore
open CertCore.Interval

def c (n : Int) : I32 := I32.ofIntWrap n

def D : CertDomain := intervalDomain (fun _ => 0) ["x"] []

def p : Program :=
  { body := .seq (.assign 0 "x" (.const (c 1))) (.skip 1), arrays := #[] }

def st (n : Int) : Interval.Abs :=
  { vars := fun v => if v = "x" then Interval.toInterval (c n) else Interval.top,
    mem := fun _ => Interval.top }

def hash : String := AstJson.programHash p

def cert : Certificate D.Abs :=
  { Certificate.ofSparse 1 3
      { point := 0, label := 0, state := some (D.initOf p) }
      [ { point := 1, label := 0, state := some (st 1) } ] with
    programHash := hash }

def encoded : String := JValue.render (CertJson.encode p cert)

def rejected (s : String) : Bool :=
  match CertDecode.decode p s with
  | .error _ => true
  | .ok _ => false

-- Huge label count.
#guard rejected (encoded.replace "\"size\":1,\"scheme\":\"none\""
  "\"size\":1000000000,\"scheme\":\"branch-history\"")
-- Negative label count.
#guard rejected (encoded.replace "\"size\":1,\"scheme\":\"none\""
  "\"size\":-1,\"scheme\":\"none\"")
-- Zero label count.
#guard rejected (encoded.replace "\"size\":1,\"scheme\":\"none\""
  "\"size\":0,\"scheme\":\"none\"")
-- Huge point.
#guard rejected (encoded.replace "\"point\":1" "\"point\":1000000000")
-- Negative point.
#guard rejected (encoded.replace "\"point\":1" "\"point\":-1")
-- Duplicate state key.
#guard rejected (encoded.replace
  "[{\"point\":1,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}}}}]"
  "[{\"point\":1,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}}}},{\"point\":1,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}}}}]")
-- states is not an array.
#guard rejected (encoded.replace
  "[{\"point\":1,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}}}}]"
  "{}")
-- Unknown array cell (program has no arrays).
#guard rejected (encoded.replace
  "{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}}}"
  "{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}},\"mem\":{\"0\":{\"lo\":0,\"hi\":0}}}")
-- Duplicate variable key.
#guard rejected (encoded.replace
  "\"x\":{\"lo\":1,\"hi\":1}"
  "\"x\":{\"lo\":1,\"hi\":1},\"x\":{\"lo\":1,\"hi\":1}")
-- Nested JSON where an interval is expected (stand-in for a cyclic/ref shape).
#guard rejected (encoded.replace
  "\"x\":{\"lo\":1,\"hi\":1}"
  "\"x\":[]")
-- Huge arrays: an array-keyed mem map is rejected for an array-free program.
#guard rejected (encoded.replace
  "{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}}}"
  "{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}},\"mem\":{\"999999999\":{\"lo\":0,\"hi\":0}}}")
-- Wrong 64-character program hash.
#guard rejected (encoded.replace hash (String.ofList (List.replicate 64 '0')))
