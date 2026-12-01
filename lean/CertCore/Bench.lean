import CertCore.Domain.IntervalInstance

/-!
# M11.3 `ble` microbenchmark

Compiled executable, not a proof. It repeatedly selects intervals from a runtime
array (bot, singleton, top, wide) and calls `ble`/`bleAbs`, so the comparison is
not a compile-time constant.

    lake exe certcore-bench 50000000
-/

open CertCore
open CertCore.Interval

def singleton (n : Int) : Interval := Interval.toInterval (I32.ofIntWrap n)

def iBot : Interval := .bot
def iTop : Interval := .itv none none (by decide)
def iWide : Interval :=
  .itv (some (I32.ofIntWrap 0)) (some (I32.ofIntWrap 100)) (by decide)

def intervals : Array Interval := #[iBot, singleton 42, singleton (-7), iTop, iWide]

def absOf (i : Interval) : Abs :=
  { vars := fun x => if x = "x" then i else .top,
    mem := fun _ => .top }

def absBot : Abs :=
  { vars := fun _ => .bot, mem := fun _ => .bot }

def absStates : Array Abs :=
  #[absBot, absOf (singleton 42), absOf iTop, absOf iWide]

def runInterval (n : Nat) : Nat :=
  let size := intervals.size
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, i, acc =>
        let x := intervals.getD (i % size) iBot
        let y := intervals.getD ((i + 1) % size) iBot
        go k (i + 1) (if ble x y then acc + 1 else acc)
  go n 0 0

def runAbs (n : Nat) : Nat :=
  let size := absStates.size
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, i, acc =>
        let x := absStates.getD (i % size) absBot
        let y := absStates.getD ((i + 1) % size) absBot
        go k (i + 1) (if bleAbs ["x"] [] x y then acc + 1 else acc)
  go n 0 0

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
