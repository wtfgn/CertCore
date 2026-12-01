import CertCore.Instrumented

open CertCore
open CertCore.CFG

/-! M9.2: branch-history instrumented step. -/

def c (n : Int) : I32 := I32.ofIntWrap n

/-- `0: if (x < 2) then 1: skip else 2: skip`. -/
def branchProg : Program where
  body := .ite 0 (.cmp .lt (.var "x") (.const (c 2))) (.skip 1) (.skip 2)
  arrays := #[]

def cfg : CFG := Program.compile branchProg
def st : State := State.init branchProg
def st2 : State := st.set "x" (c 2)

def pointOf (o : Option (Point × State × History)) : Option Point :=
  o.map (fun r => r.1)

def labelOf (o : Option (Point × State × History)) : Option History :=
  o.map (fun r => r.2.2)

-- True branch, then push `true`.
#guard pointOf (stepSharp cfg 0 st []) = some 1
#guard labelOf (stepSharp cfg 0 st []) = some [true]

-- False branch, then push `false`.
#guard pointOf (stepSharp cfg 0 st2 []) = some 2
#guard labelOf (stepSharp cfg 0 st2 []) = some [false]

-- Existing history is preserved after the pushed outcome.
#guard labelOf (stepSharp cfg 0 st [false]) = some [true, false]

-- Atomic steps do not change the label.
def assignProg : Program where
  body := .assign 0 "x" (.const (c 1))
  arrays := #[]
def assignCfg : CFG := Program.compile assignProg
def assignSt : State := State.init assignProg
#guard labelOf (stepSharp assignCfg 0 assignSt [false]) = some [false]
#guard pointOf (stepSharp assignCfg 0 assignSt [false]) = some 1

-- A failing step fails in the instrumented machine too.
def assertProg : Program where
  body := .assert 0 (.cmp .eq (.var "x") (.const (c 1)))
  arrays := #[]
def assertCfg : CFG := Program.compile assertProg
#guard (stepSharp assertCfg 0 st []).isNone
#guard (step assertCfg 0 st).isNone

-- Projection is available as a theorem.
example {p' : Point} {s' : State} {k' : History}
    (h : stepSharp cfg 0 st [] = some (p', s', k')) :
    step cfg 0 st = some (p', s') :=
  stepSharp_sound h

-- Full T9: projection and lift in one iff.
example {p' : Point} {s' : State} {k' : History}
    (h : stepSharp cfg 0 st [] = some (p', s', k')) :
    step cfg 0 st = some (p', s') ∧ k' = labelAfter cfg 0 st [] :=
  label_sim.mp h

example {p' : Point} {s' : State}
    (h : step cfg 0 st = some (p', s')) :
    stepSharp cfg 0 st [] = some (p', s', labelAfter cfg 0 st []) :=
  label_sim.mpr ⟨h, rfl⟩

-- T9/routing bridge: the finite checker label is the encoded history.
#guard encodeHistory 4 (labelAfter cfg 0 st []) =
  nextLabel 4 (.assume (.cmp .lt (.var "x") (.const (c 2))) true) (encodeHistory 4 [])
#guard encodeHistory 4 (labelAfter cfg 0 st2 []) =
  nextLabel 4 (.assume (.cmp .lt (.var "x") (.const (c 2))) false) (encodeHistory 4 [])
#guard encodeHistory 4 (labelAfter assignCfg 0 assignSt []) =
  nextLabel 4 (.atomic (.assign "x" (.const (c 1)))) (encodeHistory 4 [])