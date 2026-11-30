import CertCore.CertJson
import CertCore.Domain.IntervalInstance
import CertCore.Json

/-!
# `CertCore.TransferCli` — differential interval transfer cases

Batch request format shared with the Haskell harness:

```
{"cases":[{"op":"add","a":<interval>,"b":<interval>}, ...]}
```

Supported operations: `add`, `sub`, `mul`, `div`, `meet`, `join`, `ble`,
`refine` (with `cmp`, `c`, `positive`). Results are interval JSON or a boolean.
-/

namespace CertCore
namespace TransferCli

open Interval

def field? (fs : List (String × JValue)) (k : String) : Option JValue :=
  (fs.find? (fun p => p.1 = k)).map (fun p => p.2)

def boundOfJson : JValue → Except String (Option I32)
  | .null => .ok none
  | .int n =>
      match I32.ofInt? n with
      | some v => .ok (some v)
      | none => .error "bound out of range"
  | _ => .error "bound must be null or integer"

def intervalOfJson (j : JValue) : Except String Interval :=
  match j with
  | .object fs =>
      match field? fs "kind" with
      | some (.string "bot") => .ok .bot
      | _ =>
          match field? fs "lo", field? fs "hi" with
          | some lo, some hi => do
              let l ← boundOfJson lo
              let h ← boundOfJson hi
              .ok (ofBounds l h)
          | _, _ => .error "interval missing lo/hi"
  | _ => .error "interval must be object"

def exprOfJson : Nat → JValue → Except String Expr
  | 0, _ => .error "expression fuel exhausted"
  | n + 1, .object fs =>
      match field? fs "kind" with
      | some (.string "const") =>
          match field? fs "value" with
          | some (.int v) =>
              match I32.ofInt? v with
              | some i => .ok (.const i)
              | none => .error "const out of range"
          | _ => .error "const value"
      | some (.string "var") =>
          match field? fs "name" with
          | some (.string x) => .ok (.var x)
          | _ => .error "var name"
      | some (.string "add") =>
          match field? fs "left", field? fs "right" with
          | some l, some r => do
              let l' ← exprOfJson n l
              let r' ← exprOfJson n r
              .ok (.add l' r')
          | _, _ => .error "add operands"
      | some (.string "sub") =>
          match field? fs "left", field? fs "right" with
          | some l, some r => do
              let l' ← exprOfJson n l
              let r' ← exprOfJson n r
              .ok (.sub l' r')
          | _, _ => .error "sub operands"
      | some (.string "mul") =>
          match field? fs "left", field? fs "right" with
          | some l, some r => do
              let l' ← exprOfJson n l
              let r' ← exprOfJson n r
              .ok (.mul l' r')
          | _, _ => .error "mul operands"
      | some (.string "div") =>
          match field? fs "left", field? fs "right" with
          | some l, some r => do
              let l' ← exprOfJson n l
              let r' ← exprOfJson n r
              .ok (.div l' r')
          | _, _ => .error "div operands"
      | some (.string "read") =>
          match field? fs "array", field? fs "index" with
          | some (.int a), some i =>
              if a < 0 then .error "array" else do
                let i' ← exprOfJson n i
                .ok (.read (Int.toNat a) i')
          | _, _ => .error "read operands"
      | some (.string "len") =>
          match field? fs "array" with
          | some (.int a) => if a < 0 then .error "array" else .ok (.len (Int.toNat a))
          | _ => .error "len array"
      | _ => .error "unknown expression"
  | _ + 1, _ => .error "expression not object"

def parseVars (j : JValue) : Except String (List (String × Interval)) :=
  match j with
  | .object fs =>
      fs.foldr
        (fun (k, v) acc => do
          let vs ← acc
          let i ← intervalOfJson v
          .ok ((k, i) :: vs))
        (.ok [])
  | _ => .error "vars not object"

def parseMem (j : JValue) : Except String (List (Nat × Interval)) :=
  match j with
  | .object fs =>
      fs.foldr
        (fun (k, v) acc => do
          let vs ← acc
          let n ← match JValue.parseNat k.toUTF8.toList with
            | some (n, []) => .ok n
            | _ => .error "mem key"
          let i ← intervalOfJson v
          .ok ((n, i) :: vs))
        (.ok [])
  | _ => .error "mem not object"

def parseArrays (j : JValue) : Except String (List Nat) :=
  match j with
  | .array xs =>
      xs.foldr
        (fun v acc => do
          let ns ← acc
          match v with
          | .int n => if n < 0 then .error "array length" else .ok (Int.toNat n :: ns)
          | _ => .error "array length")
        (.ok [])
  | _ => .error "arrays not array"

def evalCase (fs : List (String × JValue)) : JValue :=
  match field? fs "expr", field? fs "vars", field? fs "mem", field? fs "arrays" with
  | some ej, some vj, some mj, some aj =>
      match exprOfJson 1000 ej, parseVars vj, parseMem mj, parseArrays aj with
      | .ok e, .ok vars, .ok mem, .ok arrays =>
          let abs : Abs :=
            { vars := fun x => (vars.find? (fun p => p.1 = x)).map (fun p => p.2) |>.getD top,
              mem := fun a => (mem.find? (fun p => p.1 = a)).map (fun p => p.2) |>.getD top }
          let lengths : Arr → Nat := fun a => arrays.getD a 0
          let arrayIdxs := List.range arrays.length
          CertJson.intervalJson (evalExprAbsOn lengths (vars.map (fun p => p.1)) arrayIdxs abs e)
      | .error e, _, _, _ => .object [("error", .string e)]
      | _, .error e, _, _ => .object [("error", .string e)]
      | _, _, .error e, _ => .object [("error", .string e)]
      | _, _, _, .error e => .object [("error", .string e)]
  | _, _, _, _ => .object [("error", .string "eval fields")]
def cmpOfString : String → Option CmpOp
  | "eq" => some .eq
  | "ne" => some .ne
  | "lt" => some .lt
  | "le" => some .le
  | "gt" => some .gt
  | "ge" => some .ge
  | _ => none

def binary (name : String) (f : Interval → Interval → Interval)
    (fs : List (String × JValue)) : JValue :=
  match field? fs "a", field? fs "b" with
  | some aj, some bj =>
      match intervalOfJson aj, intervalOfJson bj with
      | .ok a, .ok b => CertJson.intervalJson (f a b)
      | .error e, _ => .object [("error", .string e)]
      | _, .error e => .object [("error", .string e)]
  | _, _ => .object [("error", .string s!"{name}: missing operands")]

def caseJson (j : JValue) : JValue :=
  match j with
  | .object fs =>
      match field? fs "op" with
      | some (.string "eval") => evalCase fs
      | some (.string "add") => binary "add" add fs
      | some (.string "sub") => binary "sub" sub fs
      | some (.string "mul") => binary "mul" (fun _ _ => top) fs
      | some (.string "div") => binary "div" div fs
      | some (.string "meet") => binary "meet" meet fs
      | some (.string "join") => binary "join" join fs
      | some (.string "ble") =>
          match field? fs "a", field? fs "b" with
          | some aj, some bj =>
              match intervalOfJson aj, intervalOfJson bj with
              | .ok a, .ok b => .bool (ble a b)
              | .error e, _ => .object [("error", .string e)]
              | _, .error e => .object [("error", .string e)]
          | _, _ => .object [("error", .string "ble: missing operands")]
      | some (.string "refine") =>
          match field? fs "a", field? fs "cmp", field? fs "c", field? fs "positive" with
          | some aj, some (.string c), some (.int n), some (.bool pos) =>
              match intervalOfJson aj, cmpOfString c, I32.ofInt? n with
              | .ok a, some op, some cv => CertJson.intervalJson (refineVar a op cv pos)
              | .error e, _, _ => .object [("error", .string e)]
              | _, none, _ => .object [("error", .string "refine: bad cmp")]
              | _, _, none => .object [("error", .string "refine: c out of range")]
          | _, _, _, _ => .object [("error", .string "refine: bad fields")]
      | some (.string op) => .object [("error", .string s!"unknown op {op}")]
      | _ => .object [("error", .string "missing op")]
  | _ => .object [("error", .string "case not object")]

def run (j : JValue) : JValue :=
  match j with
  | .object fs =>
      match field? fs "cases" with
      | some (.array xs) => .array (xs.map caseJson)
      | _ => .object [("error", .string "missing cases")]
  | _ => .object [("error", .string "request not object")]

end TransferCli
end CertCore
