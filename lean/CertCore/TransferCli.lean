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
