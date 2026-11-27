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

end CertCore
