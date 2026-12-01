import CertCore.Domain.IntervalInstance

/-!
# M11.3 `ble` microbenchmark

Compiled executable, not a proof. It repeatedly calls the interval inclusion
test and the support-restricted `bleAbs`, then prints nanoseconds.

    lake exe certcore-bench 50000000
-/

open CertCore
open CertCore.Interval

def singleton (n : Int) : Interval := Interval.toInterval (I32.ofIntWrap n)

def a : Interval := singleton 42
def b : Interval := singleton 42

def absA : Abs :=
  { vars := fun x => if x = "x" then singleton 42 else Interval.top,
    mem := fun _ => Interval.top }

def absB : Abs :=
  { vars := fun x => if x = "x" then singleton 42 else Interval.top,
    mem := fun _ => Interval.top }

def runInterval (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (if ble a b then acc + 1 else acc)
  go n 0

def runAbs (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (if bleAbs ["x"] [] absA absB then acc + 1 else acc)
  go n 0

def main (args : List String) : IO UInt32 := do
  let n := match args with
    | [s] => s.toNat?.getD 20000000
    | _ => 20000000
  let t0 ← IO.monoNanosNow
  let ri := runInterval n
  let t1 ← IO.monoNanosNow
  let ra := runAbs n
  let t2 ← IO.monoNanosNow
  IO.println s!"interval ns={t1 - t0} checks={ri}"
  IO.println s!"abs ns={t2 - t1} checks={ra}"
  return 0
