import CertCore.Domain.IntervalInstance
import CertCore.LabelProduct

open CertCore
open CertCore.Interval

/-! M9.4: `D × Flat(K)` built from the M6 product. -/

def lengths : Arr → Nat := fun _ => 0

def D : CertDomain := intervalDomain lengths [] []

def DP : CertDomain := FlatDomain.product D 2

def p : Program :=
  { body := .skip 0, arrays := #[] }

def st : State := State.init p

-- Flat label order: equality plus top.
#guard FlatDomain.ble (some (0 : Flat 2)) (some 0)
#guard FlatDomain.ble (some (0 : Flat 2)) none
#guard !(FlatDomain.ble (some (0 : Flat 2)) (some 1))
#guard !(FlatDomain.ble none (some (0 : Flat 2)))

-- Unequal labels join to top.
#guard FlatDomain.join (some (0 : Flat 2)) (some 1) = none
#guard FlatDomain.join (some (0 : Flat 2)) (some 0) = some 0

-- The label product is a CertDomain built from M6's combinator.
example : DP.Abs = (D.Abs × FlatDomain.Abs 2) := rfl
