import CertCore.Check
import CertCore.Domain.IntervalInstance
import CertCore.Product

/-!
# M6.4 isolated-precision product test

Two interval domains track different supports:

* `Dx` tracks only `x`;
* `Dy` tracks only `y`.

Neither component proves both assertions of

    x := 1; y := 2; assert (x == 1); assert (y == 2)

while the product proves both using the OR of the component entailments.
-/

open CertCore
open CertCore.Interval

def c (n : Int) : I32 := I32.ofIntWrap n

def lengths : Arr → Nat := fun _ => 0

def Dx : CertDomain := intervalDomain lengths ["x"] []
def Dy : CertDomain := intervalDomain lengths ["y"] []
def DP : CertDomain := Product.productDomain Dx Dy

def chain : Cmd → List Cmd → Cmd
  | c, [] => c
  | c, d :: ds => .seq c (chain d ds)

def p : Program :=
  { body :=
      chain (.assign 0 "x" (.const (c 1)))
        [ .assign 1 "y" (.const (c 2)),
          .assert 2 (.cmp .eq (.var "x") (.const (c 1))),
          .assert 3 (.cmp .eq (.var "y") (.const (c 2))) ],
    arrays := #[] }

def stX (x : Int) : Interval.Abs :=
  { vars := fun v => if v = "x" then Interval.toInterval (c x) else Interval.top,
    mem := fun _ => Interval.top }

def stY (y : Int) : Interval.Abs :=
  { vars := fun v => if v = "y" then Interval.toInterval (c y) else Interval.top,
    mem := fun _ => Interval.top }

def pairStates : List (StateAt (Dx.Abs × Dy.Abs)) :=
  [ { point := 1, label := 0, state := some (stX 1, stY 0) },
    { point := 2, label := 0, state := some (stX 1, stY 2) },
    { point := 3, label := 0, state := some (stX 1, stY 2) } ]

def certP : Certificate (Product.productDomain Dx Dy).Abs :=
  { Certificate.ofSparse 1 5
      { point := 0, label := 0, state := some (Dx.initOf p, Dy.initOf p) }
      pairStates with
    programHash := "" }

def xStates : List (StateAt Dx.Abs) :=
  [ { point := 1, label := 0, state := some (stX 1) },
    { point := 2, label := 0, state := some (stX 1) },
    { point := 3, label := 0, state := some (stX 1) } ]

def certX : Certificate Dx.Abs :=
  { Certificate.ofSparse 1 5
      { point := 0, label := 0, state := some (Dx.initOf p) }
      xStates with
    programHash := "" }

def yStates : List (StateAt Dy.Abs) :=
  [ { point := 1, label := 0, state := some (stY 0) },
    { point := 2, label := 0, state := some (stY 2) },
    { point := 3, label := 0, state := some (stY 2) } ]

def certY : Certificate Dy.Abs :=
  { Certificate.ofSparse 1 5
      { point := 0, label := 0, state := some (Dy.initOf p) }
      yStates with
    programHash := "" }

#guard p.checkWF
#guard (check DP p certP).isOk
#guard !(check Dx p certX).isOk
#guard !(check Dy p certY).isOk

-- Neither component entails both assertions simultaneously.
#guard !(Dx.entails (stX 1) (.cmp .eq (.var "x") (.const (c 1))) &&
         Dx.entails (stX 1) (.cmp .eq (.var "y") (.const (c 2))))
#guard !(Dy.entails (stY 2) (.cmp .eq (.var "x") (.const (c 1))) &&
         Dy.entails (stY 2) (.cmp .eq (.var "y") (.const (c 2))))

/-- The product combines A's x fact with B's y fact for a conjunction. -/
def bBoth : BExp :=
  .and (.cmp .eq (.var "x") (.const (c 1))) (.cmp .eq (.var "y") (.const (c 2)))

#guard DP.entails (stX 1, stY 2) bBoth
#guard !(Dx.entails (stX 1) bBoth)
#guard !(Dy.entails (stY 2) bBoth)