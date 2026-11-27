import CertCore.CertDecode
import CertCore.CertJson
import CertCore.Domain.IntervalInstance

/-!
# Certificate round-trip tests (M4.4)

Run with:

    lake env lean lean/Tests/CertRoundTrip.lean

The round-trip is checked at the canonical **wire** level:
`decode (encode c)` succeeds and re-encoding the decoded certificate reproduces
the same bytes. This avoids needing a decidable equality on the function-valued
interval abstract state.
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

def topCert : Certificate D.Abs :=
  { Certificate.ofSparse 1 3
      { point := 0, label := 0, state := some
          { vars := fun _ => Interval.top, mem := fun _ => Interval.top } }
      [ { point := 1, label := 0, state := none } ] with
    programHash := hash }

def roundTrip (cert : Certificate D.Abs) : Bool :=
  match CertDecode.decode p (JValue.render (CertJson.encode p cert)) with
  | .error _ => false
  | .ok decoded =>
      JValue.render (CertJson.encode p decoded) ==
        JValue.render (CertJson.encode p cert)

#guard roundTrip cert
#guard roundTrip topCert

/-- Array summaries survive the round-trip too. -/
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

def roundTripArr (cert : Certificate DArr.Abs) : Bool :=
  match CertDecode.decode pArr (JValue.render (CertJson.encode pArr cert)) with
  | .error _ => false
  | .ok decoded =>
      JValue.render (CertJson.encode pArr decoded) ==
        JValue.render (CertJson.encode pArr cert)

#guard roundTripArr memCert
