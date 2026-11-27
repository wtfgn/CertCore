import CertCore.Semantics

/-!
# `CertCore.Json` — trusted

A deliberately small JSON AST for the certificate wire format (M4.1). It is
*not* a general-purpose JSON library: no floats, no short escapes beyond the
ones the certificate strings need, and no parser (M4.2 adds the total decoder).

The parser works on **UTF-8 bytes**, not `String.toList`: Lean's `String`
operations (`toList`, `length`, equality) depend on `Classical.choice`, which
would contaminate T10's axiom footprint. The current parser accepts ASCII
string contents (certificate variable names and field literals); non-ASCII
string bytes are rejected as malformed. That is a documented v1 limitation, not
a crash.
-/

namespace CertCore

/-- The JSON values the certificate format uses. Numbers are integers only. -/
inductive JValue where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | string (s : String)
  | array (xs : List JValue)
  | object (fields : List (String × JValue))
  deriving Repr

namespace JValue

/-- Escape the characters that occur in JSON strings. Certificate variable names
are identifiers, but the encoder should still be a total JSON string writer. -/
def escape (s : String) : String :=
  s.replace "\\" "\\\\"
    |>.replace "\"" "\\\""
    |>.replace "\n" "\\n"
    |>.replace "\r" "\\r"
    |>.replace "\t" "\\t"

/-- Render with an explicit fuel bound. -/
def renderFuel : Nat → JValue → String
  | 0, _ => ""
  | _fuel + 1, .null => "null"
  | _fuel + 1, .bool b => if b then "true" else "false"
  | _fuel + 1, .int n => toString n
  | _fuel + 1, .string s => "\"" ++ escape s ++ "\""
  | fuel + 1, .array xs =>
      "[" ++ String.intercalate "," (xs.map (renderFuel fuel)) ++ "]"
  | fuel + 1, .object fields =>
      "{" ++
        String.intercalate "," (fields.map fun (k, v) =>
          renderFuel fuel (.string k) ++ ":" ++ renderFuel fuel v) ++
      "}"

/-- Render a value as compact JSON. -/
def render (j : JValue) : String :=
  renderFuel 100000 j

/-! ## Total JSON parser over UTF-8 bytes (M4.2) -/

/-- Skip JSON whitespace. -/
def skipWs : List UInt8 → List UInt8
  | c :: cs =>
      if c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 then skipWs cs else c :: cs
  | [] => []

def isDigit (c : UInt8) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

def parseDigits : List UInt8 → Nat × List UInt8
  | c :: cs =>
      if isDigit c then
        let (n, rest) := parseDigits cs
        (n * 10 + (c.toNat - 48), rest)
      else
        (0, c :: cs)
  | [] => (0, [])

/-- Parse a canonical unsigned integer: no leading `+`, no leading zero beyond
`0`, no fraction/exponent. -/
def parseNat : List UInt8 → Option (Nat × List UInt8)
  | 48 :: rest => some (0, rest)
  | c :: rest =>
      if isDigit c then
        let (n, rest') := parseDigits (c :: rest)
        some (n, rest')
      else
        none
  | [] => none

def parseNumber : List UInt8 → Option (Int × List UInt8)
  | 45 :: rest =>
      match parseNat rest with
      | some (n, rest') => some (-(Int.ofNat n), rest')
      | none => none
  | cs =>
      match parseNat cs with
      | some (n, rest') => some (Int.ofNat n, rest')
      | none => none

/-- Parse the body of a JSON string, after the opening quote. Raw non-ASCII
bytes are rejected; accepted escape bytes become their ASCII characters. -/
def parseStringGo : List UInt8 → List Char → Option (String × List UInt8)
  | [], _ => none
  | 34 :: rest, acc => some (String.ofList acc.reverse, rest)
  | 92 :: esc :: rest, acc =>
      match esc with
      | 34 => parseStringGo rest ('"' :: acc)
      | 92 => parseStringGo rest ('\\' :: acc)
      | 47 => parseStringGo rest ('/' :: acc)
      | 98 => parseStringGo rest ('\x08' :: acc)
      | 102 => parseStringGo rest ('\x0c' :: acc)
      | 110 => parseStringGo rest ('\n' :: acc)
      | 114 => parseStringGo rest ('\r' :: acc)
      | 116 => parseStringGo rest ('\t' :: acc)
      | _ => none
  | 92 :: [], _ => none
  | c :: rest, acc =>
      if c.toNat < 32 ∨ c.toNat ≥ 128 then none
      else parseStringGo rest (Char.ofNat c.toNat :: acc)

def parseString : List UInt8 → Option (String × List UInt8)
  | 34 :: rest => parseStringGo rest []
  | _ => none

mutual

/-- Parse one JSON value. The fuel bound decreases at every nested value. -/
def parseValue : Nat → List UInt8 → Option (JValue × List UInt8)
  | 0, _ => none
  | n + 1, cs =>
      let cs := skipWs cs
      match cs with
      | 110 :: 117 :: 108 :: 108 :: rest => some (.null, rest)
      | 116 :: 114 :: 117 :: 101 :: rest => some (.bool true, rest)
      | 102 :: 97 :: 108 :: 115 :: 101 :: rest => some (.bool false, rest)
      | 34 :: _ =>
          match parseString cs with
          | some (s, rest) => some (.string s, rest)
          | none => none
      | 91 :: rest => parseArray n rest
      | 123 :: rest => parseObject n rest
      | c :: _ =>
          if isDigit c ∨ c = 45 then
            match parseNumber cs with
            | some (z, rest) => some (.int z, rest)
            | none => none
          else none
      | [] => none

def parseArrayVals : Nat → List UInt8 → Option (List JValue × List UInt8)
  | 0, _ => none
  | n + 1, cs =>
      let cs := skipWs cs
      match cs with
      | 93 :: rest => some ([], rest)
      | _ =>
          match parseValue n cs with
          | none => none
          | some (v, rest) =>
              let rest := skipWs rest
              match rest with
              | 93 :: rest' => some ([v], rest')
              | 44 :: rest' =>
                  match parseArrayVals n rest' with
                  | some (vs, rest'') => some (v :: vs, rest'')
                  | none => none
              | _ => none

def parseArray : Nat → List UInt8 → Option (JValue × List UInt8)
  | 0, _ => none
  | n + 1, cs =>
      match parseArrayVals n cs with
      | some (vs, rest) => some (.array vs, rest)
      | none => none

def parseObjectFields : Nat → List UInt8 → Option (List (String × JValue) × List UInt8)
  | 0, _ => none
  | n + 1, cs =>
      let cs := skipWs cs
      match cs with
      | 125 :: rest => some ([], rest)
      | _ =>
          match parseString cs with
          | none => none
          | some (k, rest) =>
              let rest := skipWs rest
              match rest with
              | 58 :: rest' =>
                  match parseValue n rest' with
                  | none => none
                  | some (v, rest'') =>
                      let rest'' := skipWs rest''
                      match rest'' with
                      | 125 :: rest''' => some ([(k, v)], rest''')
                      | 44 :: rest''' =>
                          match parseObjectFields n rest''' with
                          | some (fs, rest'''') => some ((k, v) :: fs, rest'''')
                          | none => none
                      | _ => none
              | _ => none

def parseObject : Nat → List UInt8 → Option (JValue × List UInt8)
  | 0, _ => none
  | n + 1, cs =>
      match parseObjectFields n cs with
      | some (fs, rest) => some (.object fs, rest)
      | none => none

end

/-- Parse a complete UTF-8 JSON document, rejecting trailing non-whitespace. -/
def parse (s : String) : Option JValue :=
  let cs := s.toUTF8.toList
  match parseValue (cs.length + 1) cs with
  | some (v, rest) => if skipWs rest = [] then some v else none
  | none => none

end JValue

end CertCore
