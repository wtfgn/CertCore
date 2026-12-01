import CertCore.Check
import CertCore.Domain.IntervalInstance

/-! M9.5 routing: a branch edge must use the successor label, not the source label. -/

open CertCore
open CertCore.Interval

def c (n : Int) : I32 := I32.ofIntWrap n

def D : CertDomain := intervalDomain (fun _ => 0) ["x"] []

/-- `0: x := 0; 1: if (x < 2) then 2: skip else 3: skip`, halt at 4. -/
def p : Program where
  body := .seq (.assign 0 "x" (.const (c 0)))
    (.ite 1 (.cmp .lt (.var "x") (.const (c 2))) (.skip 2) (.skip 3))
  arrays := #[]

def stX (n : Int) : Interval.Abs :=
  { vars := fun v => if v = "x" then Interval.toInterval (c n) else Interval.top,
    mem := fun _ => Interval.top }

def top : Interval.Abs := { vars := fun _ => Interval.top, mem := fun _ => Interval.top }

def entry : StateAt D.Abs :=
  { point := 0, label := 0, state := some (stX 0) }

/-- At the true target, label 0 would be too tight (`x=5`); label 1 is top.
Routing must select label 1. -/
def states : List (StateAt D.Abs) :=
  [ { point := 1, label := 0, state := some (stX 0) },
    { point := 1, label := 1, state := some top },
    { point := 2, label := 0, state := some (stX 5) },
    { point := 2, label := 1, state := some top },
    { point := 3, label := 0, state := some top },
    { point := 3, label := 1, state := some top } ]

def cert : Certificate D.Abs :=
  { Certificate.ofSparse 2 5 entry states with programHash := "" }

#guard p.checkWF
#guard cert.wellFormed p
#guard (check D p cert).isOk

/-- The routed edge really is the one that accepts: the same-label obligation
would fail if `checkEdgeLabels` looked at point 1 label 0. -/
example : D.ble (D.transfer (.assume (.cmp .lt (.var "x") (.const (c 2))) true) (stX 0)) (stX 5) = false := by
  native_decide

/-- Entry label 1 is unreachable and may be explicit bot; init only checks the
certificate's entry label 0. -/
def botEntryStates : List (StateAt D.Abs) :=
  { point := 0, label := 1, state := none } :: states

def botEntryCert : Certificate D.Abs :=
  { Certificate.ofSparse 2 5 entry botEntryStates with programHash := "" }

#guard botEntryCert.wellFormed p
#guard (check D p botEntryCert).isOk