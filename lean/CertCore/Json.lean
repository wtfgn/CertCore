import CertCore.Semantics

/-!
# `CertCore.Json` — trusted

A deliberately small JSON AST for the certificate wire format (M4.1). It is
*not* a general-purpose JSON library: no floats, no short escapes beyond the
ones the certificate strings need, and no parser (M4.2 adds the total decoder).

The encoder is canonical for the v1 certificate: object fields are emitted in a
fixed order, variable keys are sorted, and states are emitted in ascending
`(point, label)` order.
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

/-- Render with an explicit fuel bound. `render` supplies a bound larger than the
value's structural size, so every recursive call has fuel to spare. -/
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

end JValue

/-! ## Total JSON parser (M4.2)

The parser is a recursive descent over `List Char` with an explicit fuel bound.
Every branch returns `Option`; there is no `partial`, no exception, and no
recursion outside the fuel argument. The caller maps `none` to
`Diagnostic.malformed`.
-/

namespace JValue

/-- Skip JSON whitespace. -/
def skipWs : List Char → List Char
  | c :: cs =>
      if c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' then skipWs cs else c :: cs
  | [] => []

def isDigit (c : Char) : Bool := decide (48 ≤ c.val ∧ c.val ≤ 57)

/-- Parse a nonempty digit sequence. -/
def parseDigits : List Char → Nat × List Char
  | c :: cs =>
      if isDigit c then
        let (n, rest) := parseDigits cs
        (n * 10 + (c.val.toNat - 48), rest)
      else
        (0, c :: cs)
  | [] => (0, [])

/-- Parse a canonical unsigned integer: no leading `+`, no leading zero beyond
`0`, no fraction/exponent. -/
def parseNat : List Char → Option (Nat × List Char)
  | '0' :: rest => some (0, rest)
  | c :: rest =>
      if isDigit c then
        let (n, rest') := parseDigits (c :: rest)
        some (n, rest')
      else
        none
  | [] => none

/-- Parse an integer, allowing one leading minus. -/
def parseNumber : List Char → Option (Int × List Char)
  | '-' :: rest =>
      match parseNat rest with
      | some (n, rest') => some (-(Int.ofNat n), rest')
      | none => none
  | cs =>
      match parseNat cs with
      | some (n, rest') => some (Int.ofNat n, rest')
      | none => none

/-- Parse the body of a JSON string, after the opening quote. -/
def parseStringGo : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: rest, acc => some (String.ofList acc.reverse, rest)
  | '\\' :: esc :: rest, acc =>
      match esc with
      | '"' => parseStringGo rest ('"' :: acc)
      | '\\' => parseStringGo rest ('\\' :: acc)
      | '/' => parseStringGo rest ('/' :: acc)
      | 'b' => parseStringGo rest ('\x08' :: acc)
      | 'f' => parseStringGo rest ('\x0c' :: acc)
      | 'n' => parseStringGo rest ('\n' :: acc)
      | 'r' => parseStringGo rest ('\r' :: acc)
      | 't' => parseStringGo rest ('\t' :: acc)
      | _ => none
  | '\\' :: [], _ => none
  | c :: rest, acc =>
      if c.val < 32 then none else parseStringGo rest (c :: acc)

def parseString : List Char → Option (String × List Char)
  | '"' :: rest => parseStringGo rest []
  | _ => none

mutual

/-- Parse one JSON value. The fuel bound decreases at every nested value. -/
def parseValue : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | n + 1, cs =>
      let cs := skipWs cs
      match cs with
      | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
      | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, rest)
      | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, rest)
      | '"' :: _ =>
          match parseString cs with
          | some (s, rest) => some (.string s, rest)
          | none => none
      | '[' :: rest => parseArray n rest
      | '{' :: rest => parseObject n rest
      | c :: _ =>
          if isDigit c ∨ c = '-' then
            match parseNumber cs with
            | some (z, rest) => some (.int z, rest)
            | none => none
          else none
      | [] => none

/-- Parse the comma-separated values after `[`. -/
def parseArrayVals : Nat → List Char → Option (List JValue × List Char)
  | 0, _ => none
  | n + 1, cs =>
      let cs := skipWs cs
      match cs with
      | ']' :: rest => some ([], rest)
      | _ =>
          match parseValue n cs with
          | none => none
          | some (v, rest) =>
              let rest := skipWs rest
              match rest with
              | ']' :: rest' => some ([v], rest')
              | ',' :: rest' =>
                  match parseArrayVals n rest' with
                  | some (vs, rest'') => some (v :: vs, rest'')
                  | none => none
              | _ => none

def parseArray : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | n + 1, cs =>
      match parseArrayVals n cs with
      | some (vs, rest) => some (.array vs, rest)
      | none => none

/-- Parse the comma-separated fields after `{`. Duplicate keys are not rejected
here; the certificate decoder's exact-field checks do that. -/
def parseObjectFields : Nat → List Char → Option (List (String × JValue) × List Char)
  | 0, _ => none
  | n + 1, cs =>
      let cs := skipWs cs
      match cs with
      | '}' :: rest => some ([], rest)
      | _ =>
          match parseString cs with
          | none => none
          | some (k, rest) =>
              let rest := skipWs rest
              match rest with
              | ':' :: rest' =>
                  match parseValue n rest' with
                  | none => none
                  | some (v, rest'') =>
                      let rest'' := skipWs rest''
                      match rest'' with
                      | '}' :: rest''' => some ([(k, v)], rest''')
                      | ',' :: rest''' =>
                          match parseObjectFields n rest''' with
                          | some (fs, rest'''') => some ((k, v) :: fs, rest'''')
                          | none => none
                      | _ => none
              | _ => none

def parseObject : Nat → List Char → Option (JValue × List Char)
  | 0, _ => none
  | n + 1, cs =>
      match parseObjectFields n cs with
      | some (fs, rest) => some (.object fs, rest)
      | none => none

end

/-- Parse a complete JSON document, rejecting trailing non-whitespace. -/
def parse (s : String) : Option JValue :=
  let cs := s.toList
  match parseValue (cs.length + 1) cs with
  | some (v, rest) => if skipWs rest = [] then some v else none
  | none => none

end JValue

end CertCore
