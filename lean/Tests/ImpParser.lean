import CertCore.ImpParser

/-!
# `.imp` parser tests (M4.5a)

Run with:

    lake env lean lean/Tests/ImpParser.lean

Pins the three fixtures against the hand-written `Program` encodings in
`Tests/Examples.lean`, plus an `if`/`else` and array-declaration case.
-/

open CertCore

def c (n : Int) : I32 := I32.ofIntWrap n

def chain : Cmd → List Cmd → Cmd
  | c, [] => c
  | c, d :: ds => .seq c (chain d ds)

def safeProg : Program :=
  { body :=
      chain (.assign 0 "x" (.const (c 0)))
        [ .assign 1 "y" (.const (c 1)),
          .while 2 (.cmp .lt (.var "x") (.const (c 3)))
            (.assign 3 "x" (.add (.var "x") (.const (c 1)))),
          .assert 4 (.cmp .eq (.var "x") (.const (c 3))) ],
    arrays := #[] }

def safeSrc : String :=
  "// expect: safe\nx := 0;\ny := 1;\nwhile (x < 3) {\n  x := x + 1;\n}\nassert (x == 3);\n"

#guard (match ImpParser.parse safeSrc with
  | .ok p => p = safeProg
  | .error _ => false)
#guard safeProg.checkWF

def divProg : Program :=
  { body :=
      chain (.assign 0 "x" (.const (c 0)))
        [ .assign 1 "y" (.div (.const (c 10)) (.var "x")) ],
    arrays := #[] }

def divSrc : String :=
  "x := 0;\ny := 10 / x;\n"

#guard (match ImpParser.parse divSrc with
  | .ok p => p = divProg
  | .error _ => false)
#guard divProg.checkWF

def arrProg : Program :=
  { body :=
      chain (.assign 0 "i" (.const (c 3)))
        [ .store 1 0 (.var "i") (.const (c 1)) ],
    arrays := #[3] }

def arrSrc : String :=
  "array a[3];\ni := 3;\na[i] := 1;\n"

#guard (match ImpParser.parse arrSrc with
  | .ok p => p = arrProg
  | .error _ => false)
#guard arrProg.checkWF

/-- `if`/`else` and `len` parse with source-preorder points. -/
def ifProg : Program :=
  { body :=
      chain (.assign 0 "x" (.const (c 1)))
        [ .ite 1 (.cmp .lt (.var "x") (.const (c 3)))
            (.assign 2 "y" (.const (c 1)))
            (.assign 3 "y" (.const (c 2))),
          .assign 4 "z" (.len 0) ],
    arrays := #[2] }

def ifSrc : String :=
  "array a[2];\nx := 1;\nif (x < 3) { y := 1; } else { y := 2; }\nz := len(a);\n"

#guard (match ImpParser.parse ifSrc with
  | .ok p => p = ifProg
  | .error _ => false)
#guard ifProg.checkWF

#guard (match ImpParser.parse "x := ;" with
  | .error _ => true
  | .ok _ => false)


#guard (match ImpParser.parse "x := 0; if (x < 3) { y := 1; }" with
  | .error _ => true
  | .ok _ => false)
#guard (match ImpParser.parse "while (x < 3) { }" with
  | .error _ => true
  | .ok _ => false)
#guard (match ImpParser.parse "" with
  | .error _ => true
  | .ok _ => false)