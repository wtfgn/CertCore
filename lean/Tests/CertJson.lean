import CertCore.CertJson
import CertCore.Domain.IntervalInstance

/-!
# Certificate JSON encoder tests (M4.1)

Run with:

    lake env lean lean/Tests/CertJson.lean

Pins the canonical v1 encoding: top-level field order, flat label descriptor,
entry, sorted states, top omission, and the whole-state `bot` marker.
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

def hash : String :=
  "0000000000000000000000000000000000000000000000000000000000000000"

def cert : Certificate D.Abs :=
  { Certificate.ofSparse 1 3
      { point := 0, label := 0, state := some (D.initOf p) }
      [ { point := 1, label := 0, state := some (st 1) } ] with
    programHash := hash }

def expected : String :=
  "{\"format\":\"certcore/1\",\"program_hash\":\"0000000000000000000000000000000000000000000000000000000000000000\",\"domain\":{\"kind\":\"interval\"},\"labels\":{\"kind\":\"flat\",\"size\":1,\"scheme\":\"none\"},\"entry\":{\"point\":0,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":0,\"hi\":0}}}},\"states\":[{\"point\":1,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}}}}]}"

#guard JValue.render (CertJson.encode p cert) = expected

/-- The top-level encoder omits a top variable and uses the bot marker for an
explicit certificate `none`. -/
def topCert : Certificate D.Abs :=
  { Certificate.ofSparse 1 3
      { point := 0, label := 0, state := some
          { vars := fun _ => Interval.top, mem := fun _ => Interval.top } }
      [ { point := 1, label := 0, state := none } ] with
    programHash := hash }

#guard (JValue.render (CertJson.encode p topCert)).contains "\"vars\":{}"
#guard (JValue.render (CertJson.encode p topCert)).contains "\"states\":[{\"point\":1,\"label\":0,\"state\":{\"kind\":\"bot\"}}]"

/-- Array summaries are emitted under `mem`, with decimal array keys. -/
def pArr : Program :=
  { body := .store 0 0 (.const (c 0)) (.const (c 1)), arrays := #[2] }

def DArr : CertDomain :=
  intervalDomain (fun _ => 2) [] [0]

def memAbs : Interval.Abs :=
  { vars := fun _ => Interval.top,
    mem := fun a => if a = 0 then Interval.ofBounds (some (c 10)) (some (c 20))
      else Interval.top }

def memCert : Certificate DArr.Abs :=
  { Certificate.ofSparse 1 2
      { point := 0, label := 0, state := some memAbs } [] with
    programHash := hash }

#guard (JValue.render (CertJson.encode pArr memCert)).contains
  "\"mem\":{\"0\":{\"lo\":10,\"hi\":20}}"
/-- The checked encoder rejects non-flat labels and malformed hashes. -/
def badLabels : Certificate D.Abs := { cert with labels := 2 }
def badHash : Certificate D.Abs := { cert with programHash := "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz" }

#guard (CertJson.encode? p badLabels).isNone
#guard (CertJson.encode? p badHash).isNone
#guard JValue.render (CertJson.encode p badLabels) = "null"