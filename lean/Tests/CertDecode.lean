import CertCore.AstJson
import CertCore.CertDecode
import CertCore.CertJson
import CertCore.Domain.IntervalInstance

/-!
# Certificate decoder tests (M4.2)

Run with:

    lake env lean lean/Tests/CertDecode.lean

Pins the total decoder: the encoder's golden bytes decode, and a table of
malformed/impossible certificates is rejected with a typed diagnostic.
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

#guard (CertDecode.decode p encoded).isOk

-- 1. not JSON
#guard rejected ""
-- 2. trailing garbage
#guard rejected (encoded ++ "x")
-- 3. unknown top-level field
#guard rejected (encoded.replace "\"format\":" "\"extra\":0,\"format\":")
-- 4. duplicate top-level field
#guard rejected (encoded.replace "\"format\":" "\"format\":\"certcore/1\",\"format\":")
-- 5. wrong format version
#guard rejected (encoded.replace "\"certcore/1\"" "\"certcore/2\"")
-- 6. bad program hash length
#guard rejected (encoded.replace hash (String.ofList (List.replicate 63 '0')))
-- 7. unsupported domain
#guard rejected (encoded.replace "\"kind\":\"interval\"" "\"kind\":\"octagon\"")
-- 8. bad label scheme
#guard rejected (encoded.replace "\"scheme\":\"none\"" "\"scheme\":\"branch-history\"")
-- 9. inverted interval
#guard rejected (encoded.replace "\"lo\":0,\"hi\":0" "\"lo\":0,\"hi\":-1")
-- 10. explicit top interval
#guard rejected (encoded.replace "\"x\":{\"lo\":0,\"hi\":0}"
  "\"x\":{\"lo\":null,\"hi\":null}")
-- 11. unknown variable
#guard rejected (encoded.replace "\"x\"" "\"z\"")
-- 12. invalid number
#guard rejected (encoded.replace "\"point\":1" "\"point\":01")
-- 13. bot with extra fields
#guard rejected (encoded.replace "\"kind\":\"itv\"" "\"kind\":\"bot\",\"vars\":{}")
-- 14. halt-point state
#guard rejected (encoded.replace
  "[{\"point\":1,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}}}}]"
  "[{\"point\":2,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{}}}]")
-- 15. entry key repeated
#guard rejected (encoded.replace
  "[{\"point\":1,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{\"x\":{\"lo\":1,\"hi\":1}}}}]"
  "[{\"point\":0,\"label\":0,\"state\":{\"kind\":\"itv\",\"vars\":{}}}]")

-- A well-formed but wrong 64-character hash must be rejected by decoding.
#guard rejected (encoded.replace hash (String.ofList (List.replicate 64 '0')))