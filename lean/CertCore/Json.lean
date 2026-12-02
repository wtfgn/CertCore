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

/-- Choice-free JSON rendering to UTF-8 bytes, used for `program_hash`. -/
def bytesOfNat (n : Nat) : List UInt8 := (Nat.repr n).toUTF8.toList

def bytesOfInt (n : Int) : List UInt8 := (Int.repr n).toUTF8.toList

def escapeBytes : List UInt8 -> List UInt8
  | [] => []
  | b :: bs =>
      (if b = 34 then [92, 34]
       else if b = 92 then [92, 92]
       else if b = 10 then [92, 110]
       else if b = 13 then [92, 114]
       else if b = 9 then [92, 116]
       else [b]) ++ escapeBytes bs

def quoteBytes (s : String) : List UInt8 :=
  [34] ++ escapeBytes s.toUTF8.toList ++ [34]

/-- Insert `p` into `ps`, keeping object keys ascending under `String.compare`. -/
def insertField (p : String × JValue) : List (String × JValue) → List (String × JValue)
  | [] => [p]
  | q :: qs =>
      match String.compare p.1 q.1 with
      | .lt => p :: q :: qs
      | _ => q :: insertField p qs

/-- Sort object fields by key.

The canonical byte renderer applies this, so the bytes used for `program_hash`
are lexicographic-by-key and do not depend on the order a caller used to build
an `.object`. Callers of `renderBytes` do not need to hand-sort their fields. -/
def sortFields : List (String × JValue) → List (String × JValue)
  | [] => []
  | p :: ps => insertField p (sortFields ps)

mutual

def renderBytesFuel : Nat -> JValue -> List UInt8
  | 0, _ => []
  | _fuel + 1, .null => [110, 117, 108, 108]
  | _fuel + 1, .bool b => if b then [116, 114, 117, 101] else [102, 97, 108, 115, 101]
  | _fuel + 1, .int n => bytesOfInt n
  | _fuel + 1, .string s => quoteBytes s
  | fuel + 1, .array xs =>
      [91] ++ renderBytesList fuel xs ++ [93]
  | fuel + 1, .object fields =>
      [123] ++ renderBytesFields fuel (sortFields fields) ++ [125]

def renderBytesList (fuel : Nat) : List JValue -> List UInt8
  | [] => []
  | [x] => renderBytesFuel fuel x
  | x :: y :: xs => renderBytesFuel fuel x ++ [44] ++ renderBytesList fuel (y :: xs)

def renderBytesFields (fuel : Nat) : List (Prod String JValue) -> List UInt8
  | [] => []
  | [(k, v)] => quoteBytes k ++ [58] ++ renderBytesFuel fuel v
  | (k, v) :: rest =>
      quoteBytes k ++ [58] ++ renderBytesFuel fuel v ++ [44] ++
        renderBytesFields fuel rest

end

def renderBytes (j : JValue) : List UInt8 := renderBytesFuel 100000 j
/-! ## Total JSON parser over UTF-8 bytes (M4.2) -/

/-- Skip JSON whitespace. -/
def skipWs : List UInt8 → List UInt8
  | c :: cs =>
      if c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 then skipWs cs else c :: cs
  | [] => []

def isDigit (c : UInt8) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

def parseDigits (acc : Nat) : List UInt8 → Nat × List UInt8
  | c :: cs =>
      if isDigit c then
        parseDigits (acc * 10 + (c.toNat - 48)) cs
      else
        (acc, c :: cs)
  | [] => (acc, [])

/-- Parse a canonical unsigned integer: no leading `+`, no leading zero beyond
`0`, no fraction/exponent. -/
def parseNat : List UInt8 → Option (Nat × List UInt8)
  | 48 :: rest => some (0, rest)
  | c :: rest =>
      if isDigit c then
        some (parseDigits 0 (c :: rest))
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

def isCont (b : UInt8) : Bool := decide (128 <= b.toNat ∧ b.toNat <= 191)

def hexVal (b : UInt8) : Option Nat :=
  if 48 <= b.toNat ∧ b.toNat <= 57 then some (b.toNat - 48)
  else if 65 <= b.toNat ∧ b.toNat <= 70 then some (b.toNat - 55)
  else if 97 <= b.toNat ∧ b.toNat <= 102 then some (b.toNat - 87)
  else none

def parseHex4 : List UInt8 -> Option (Nat × List UInt8)
  | a :: b :: c :: d :: rest =>
      match hexVal a, hexVal b, hexVal c, hexVal d with
      | some x, some y, some z, some w =>
          some (x * 4096 + y * 256 + z * 16 + w, rest)
      | _, _, _, _ => none
  | _ => none

def validCode (n : Nat) : Bool :=
  n <= 1114111 ∧ ¬ (55296 <= n ∧ n <= 57343)

def decodeUtf8At : List UInt8 -> Option (Char × List UInt8)
  | b0 :: b1 :: rest =>
      if 194 <= b0.toNat ∧ b0.toNat <= 223 ∧ isCont b1 then
        some (Char.ofNat ((b0.toNat - 192) * 64 + (b1.toNat - 128)), rest)
      else
        match rest with
        | b2 :: rest2 =>
            if 224 <= b0.toNat ∧ b0.toNat <= 239 ∧ isCont b1 ∧ isCont b2 then
              let n := (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)
              if 2048 <= n ∧ validCode n then some (Char.ofNat n, rest2) else none
            else
              match rest2 with
              | b3 :: rest3 =>
                  if 240 <= b0.toNat ∧ b0.toNat <= 244 ∧ isCont b1 ∧ isCont b2 ∧ isCont b3 then
                    let n := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 +
                      (b2.toNat - 128) * 64 + (b3.toNat - 128)
                    if 65536 <= n ∧ validCode n then some (Char.ofNat n, rest3) else none
                  else none
              | [] => none
        | [] => none
  | _ => none

def parseStringGo : Nat -> List UInt8 -> List Char -> Option (String × List UInt8)
  | 0, _, _ => none
  | _fuel + 1, [], _ => none
  | _fuel + 1, 34 :: rest, acc => some (String.ofList acc.reverse, rest)
  | fuel + 1, 92 :: 117 :: rest, acc =>
      match parseHex4 rest with
      | some (n, rest') =>
          if 55296 ≤ n ∧ n ≤ 56319 then
            match rest' with
            | 92 :: 117 :: rest2 =>
                match parseHex4 rest2 with
                | some (m, rest3) =>
                    if 56320 ≤ m ∧ m ≤ 57343 then
                      let cp := 65536 + (n - 55296) * 1024 + (m - 56320)
                      parseStringGo fuel rest3 (Char.ofNat cp :: acc)
                    else none
                | none => none
            | _ => none
          else if validCode n then
            parseStringGo fuel rest' (Char.ofNat n :: acc)
          else none
      | none => none
  | fuel + 1, 92 :: esc :: rest, acc =>
      match esc with
      | 34 => parseStringGo fuel rest ('"' :: acc)
      | 92 => parseStringGo fuel rest ('\\' :: acc)
      | 47 => parseStringGo fuel rest ('/' :: acc)
      | 98 => parseStringGo fuel rest ('\x08' :: acc)
      | 102 => parseStringGo fuel rest ('\x0c' :: acc)
      | 110 => parseStringGo fuel rest ('\n' :: acc)
      | 114 => parseStringGo fuel rest ('\r' :: acc)
      | 116 => parseStringGo fuel rest ('\t' :: acc)
      | _ => none
  | _fuel + 1, 92 :: [], _ => none
  | fuel + 1, c :: rest, acc =>
      if c.toNat < 32 then none
      else if c.toNat < 128 then parseStringGo fuel rest (Char.ofNat c.toNat :: acc)
      else
        match decodeUtf8At (c :: rest) with
        | some (ch, rest') => parseStringGo fuel rest' (ch :: acc)
        | none => none

def parseString (fuel : Nat) : List UInt8 -> Option (String × List UInt8)
  | 34 :: rest => parseStringGo fuel rest []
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
          match parseString n cs with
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
          match parseString n cs with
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
