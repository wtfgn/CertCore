import CertCore.Semantics

/-!
# `CertCore.ImpParser` — trusted frontend (M4.5a)

A total recursive-descent parser for the `.imp` surface syntax. Every recursive
function carries an explicit fuel bound and decreases it; there is no `partial`
and no unfinished proof. Points are assigned in source pre-order after parsing.
-/

namespace CertCore

namespace ImpParser

inductive Token where
  | ident (s : String)
  | num (n : Int)
  | sym (s : String)
  | eof
  deriving Repr, DecidableEq

abbrev P (α : Type) := Except String α

def isLetter (c : Char) : Bool :=
  decide (65 ≤ c.val ∧ c.val ≤ 90) ||
  decide (97 ≤ c.val ∧ c.val ≤ 122) ||
  c = '_'

def isDigit (c : Char) : Bool := decide (48 ≤ c.val ∧ c.val ≤ 57)

def digitsVal (cs : List Char) : Nat :=
  cs.foldl (fun n c => n * 10 + (c.val.toNat - 48)) 0

def takeWhile (p : Char → Bool) : List Char → String × List Char
  | c :: cs =>
      if p c then
        let (s, rest) := takeWhile p cs
        (String.ofList (c :: s.toList), rest)
      else
        ("", c :: cs)
  | [] => ("", [])

def skipSpace : List Char → List Char
  | ' ' :: cs => skipSpace cs
  | '\t' :: cs => skipSpace cs
  | '\n' :: cs => skipSpace cs
  | '\r' :: cs => skipSpace cs
  | '/' :: '/' :: cs => skipLine cs
  | cs => cs
where
  skipLine : List Char → List Char
    | '\n' :: cs => skipSpace cs
    | _ :: cs => skipLine cs
    | [] => []

def two (a b : Char) : String := String.ofList [a, b]

mutual

def lex : Nat → List Char → P (List Token)
  | 0, _ => .error "lexer fuel exhausted"
  | n + 1, cs =>
      let cs := skipSpace cs
      match cs with
      | [] => .ok [.eof]
      | c :: rest =>
          if isLetter c then
            let (s, rest') := takeWhile isLetter cs
            match lex n rest' with
            | .ok ts => .ok (.ident s :: ts)
            | .error e => .error e
          else if isDigit c then
            let (s, rest') := takeWhile isDigit cs
            match lex n rest' with
            | .ok ts => .ok (.num (Int.ofNat (digitsVal s.toList)) :: ts)
            | .error e => .error e
          else if c = '(' ∨ c = ')' ∨ c = '{' ∨ c = '}' ∨ c = '[' ∨ c = ']' ∨
              c = ';' ∨ c = ':' ∨ c = '+' ∨ c = '-' ∨ c = '*' ∨ c = '/' ∨
              c = '<' ∨ c = '>' ∨ c = '=' ∨ c = '!' ∨ c = '&' ∨ c = '|' then
            match rest with
            | d :: rest' =>
                let s := two c d
                if s = ":=" ∨ s = "==" ∨ s = "!=" ∨ s = "<=" ∨ s = ">=" ∨
                    s = "&&" ∨ s = "||" then
                  match lex n rest' with
                  | .ok ts => .ok (.sym s :: ts)
                  | .error e => .error e
                else
                  match lex n rest with
                  | .ok ts => .ok (.sym (String.ofList [c]) :: ts)
                  | .error e => .error e
            | [] =>
                match lex n [] with
                | .ok ts => .ok (.sym (String.ofList [c]) :: ts)
                | .error e => .error e
          else
            .error s!"unexpected character {c}"

end

def peek : List Token → Token
  | [] => .eof
  | t :: _ => t

def expectSym (toks : List Token) (s : String) : P (List Token) :=
  match toks with
  | .sym s' :: rest => if s' = s then .ok rest else .error s!"expected {s}, got {s'}"
  | _ => .error s!"expected {s}"

def expectWord (toks : List Token) (s : String) : P (List Token) :=
  match toks with
  | .ident s' :: rest => if s' = s then .ok rest else .error s!"expected {s}, got {s'}"
  | _ => .error s!"expected {s}"

def expectIdent (toks : List Token) : P (String × List Token) :=
  match toks with
  | .ident s :: rest => .ok (s, rest)
  | _ => .error "expected identifier"

def expectNum (toks : List Token) : P (Int × List Token) :=
  match toks with
  | .num n :: rest => .ok (n, rest)
  | _ => .error "expected number"

def lookupArr (arrays : List (String × Arr × Nat)) (name : String) : Option Arr :=
  (arrays.find? (fun p => p.1 = name)).map (fun p => p.2.1)

mutual

def parseAtom : Nat → List Token → List (String × Arr × Nat) → P (Expr × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match toks with
      | .num z :: rest =>
          match I32.ofInt? z with
          | some i => .ok (.const i, rest)
          | none => .error "integer literal out of range"
      | .sym "-" :: .num z :: rest =>
          match I32.ofInt? (-z) with
          | some i => .ok (.const i, rest)
          | none => .error "integer literal out of range"
      | .sym "(" :: rest =>
          match parseExpr n rest arrays with
          | .error e => .error e
          | .ok (e, rest') =>
              match expectSym rest' ")" with
              | .error e => .error e
              | .ok rest'' => .ok (e, rest'')
      | .ident "len" :: rest =>
          match expectSym rest "(" with
          | .error e => .error e
          | .ok rest' =>
              match expectIdent rest' with
              | .error e => .error e
              | .ok (name, rest'') =>
                  match expectSym rest'' ")" with
                  | .error e => .error e
                  | .ok rest''' =>
                      match lookupArr arrays name with
                      | some a => .ok (.len a, rest''')
                      | none => .error s!"unknown array {name}"
      | .ident name :: rest =>
          match rest with
          | .sym "[" :: rest' =>
              match parseExpr n rest' arrays with
              | .error e => .error e
              | .ok (i, rest'') =>
                  match expectSym rest'' "]" with
                  | .error e => .error e
                  | .ok rest''' =>
                      match lookupArr arrays name with
                      | some a => .ok (.read a i, rest''')
                      | none => .error s!"unknown array {name}"
          | _ => .ok (.var name, rest)
      | _ => .error "expected expression"

def parseTerm : Nat → List Token → List (String × Arr × Nat) → P (Expr × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match parseAtom n toks arrays with
      | .error e => .error e
      | .ok (l, rest) => parseTermTail n l rest arrays

def parseTermTail : Nat → Expr → List Token → List (String × Arr × Nat) → P (Expr × List Token)
  | 0, _, _, _ => .error "parser fuel exhausted"
  | n + 1, l, toks, arrays =>
      match toks with
      | .sym "*" :: rest =>
          match parseAtom n rest arrays with
          | .error e => .error e
          | .ok (r, rest') => parseTermTail n (.mul l r) rest' arrays
      | .sym "/" :: rest =>
          match parseAtom n rest arrays with
          | .error e => .error e
          | .ok (r, rest') => parseTermTail n (.div l r) rest' arrays
      | _ => .ok (l, toks)

def parseExpr : Nat → List Token → List (String × Arr × Nat) → P (Expr × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match parseTerm n toks arrays with
      | .error e => .error e
      | .ok (l, rest) => parseExprTail n l rest arrays

def parseExprTail : Nat → Expr → List Token → List (String × Arr × Nat) → P (Expr × List Token)
  | 0, _, _, _ => .error "parser fuel exhausted"
  | n + 1, l, toks, arrays =>
      match toks with
      | .sym "+" :: rest =>
          match parseTerm n rest arrays with
          | .error e => .error e
          | .ok (r, rest') => parseExprTail n (.add l r) rest' arrays
      | .sym "-" :: rest =>
          match parseTerm n rest arrays with
          | .error e => .error e
          | .ok (r, rest') => parseExprTail n (.sub l r) rest' arrays
      | _ => .ok (l, toks)

def parseCmp : List Token → P (CmpOp × List Token)
  | .sym "==" :: rest => .ok (.eq, rest)
  | .sym "!=" :: rest => .ok (.ne, rest)
  | .sym "<" :: rest => .ok (.lt, rest)
  | .sym "<=" :: rest => .ok (.le, rest)
  | .sym ">" :: rest => .ok (.gt, rest)
  | .sym ">=" :: rest => .ok (.ge, rest)
  | _ => .error "expected comparison"

def parseBoolFactor : Nat → List Token → List (String × Arr × Nat) → P (BExp × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match toks with
      | .sym "!" :: rest =>
          match parseBoolFactor n rest arrays with
          | .error e => .error e
          | .ok (b, rest') => .ok (.not b, rest')
      | .sym "(" :: rest =>
          match parseBool n rest arrays with
          | .error e => .error e
          | .ok (b, rest') =>
              match expectSym rest' ")" with
              | .error e => .error e
              | .ok rest'' => .ok (b, rest'')
      | _ =>
          match parseExpr n toks arrays with
          | .error e => .error e
          | .ok (l, rest) =>
              match parseCmp rest with
              | .error e => .error e
              | .ok (op, rest') =>
                  match parseExpr n rest' arrays with
                  | .error e => .error e
                  | .ok (r, rest'') => .ok (.cmp op l r, rest'')

def parseBoolTerm : Nat → List Token → List (String × Arr × Nat) → P (BExp × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match parseBoolFactor n toks arrays with
      | .error e => .error e
      | .ok (b, rest) => parseBoolTermTail n b rest arrays

def parseBoolTermTail : Nat → BExp → List Token → List (String × Arr × Nat) → P (BExp × List Token)
  | 0, _, _, _ => .error "parser fuel exhausted"
  | n + 1, b, toks, arrays =>
      match toks with
      | .sym "&&" :: rest =>
          match parseBoolFactor n rest arrays with
          | .error e => .error e
          | .ok (c, rest') => parseBoolTermTail n (.and b c) rest' arrays
      | _ => .ok (b, toks)

def parseBool : Nat → List Token → List (String × Arr × Nat) → P (BExp × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match parseBoolTerm n toks arrays with
      | .error e => .error e
      | .ok (b, rest) => parseBoolTail n b rest arrays

def parseBoolTail : Nat → BExp → List Token → List (String × Arr × Nat) → P (BExp × List Token)
  | 0, _, _, _ => .error "parser fuel exhausted"
  | n + 1, b, toks, arrays =>
      match toks with
      | .sym "||" :: rest =>
          match parseBoolTerm n rest arrays with
          | .error e => .error e
          | .ok (c, rest') => parseBoolTail n (.or b c) rest' arrays
      | _ => .ok (b, toks)

end

def chain : Cmd → List Cmd → Cmd
  | c, [] => c
  | c, d :: ds => .seq c (chain d ds)

mutual

def parseStmt : Nat → List Token → List (String × Arr × Nat) → P (Cmd × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match toks with
      | .ident "skip" :: rest =>
          match expectSym rest ";" with
          | .error e => .error e
          | .ok rest' => .ok (.skip 0, rest')
      | .ident "assert" :: rest =>
          match expectSym rest "(" with
          | .error e => .error e
          | .ok rest' =>
              match parseBool n rest' arrays with
              | .error e => .error e
              | .ok (b, rest'') =>
                  match expectSym rest'' ")" with
                  | .error e => .error e
                  | .ok rest''' =>
                      match expectSym rest''' ";" with
                      | .error e => .error e
                      | .ok rest4 => .ok (.assert 0 b, rest4)
      | .ident "if" :: rest =>
          match expectSym rest "(" with
          | .error e => .error e
          | .ok rest' =>
              match parseBool n rest' arrays with
              | .error e => .error e
              | .ok (b, rest'') =>
                  match expectSym rest'' ")" with
                  | .error e => .error e
                  | .ok rest''' =>
                      match parseBlock n rest''' arrays with
                      | .error e => .error e
                      | .ok (t, rest4) =>
                          match rest4 with
                          | .ident "else" :: rest5 =>
                              match parseBlock n rest5 arrays with
                              | .error e => .error e
                              | .ok (e, rest6) => .ok (.ite 0 b t e, rest6)
                          | _ => .error "if requires an else block"
      | .ident "while" :: rest =>
          match expectSym rest "(" with
          | .error e => .error e
          | .ok rest' =>
              match parseBool n rest' arrays with
              | .error e => .error e
              | .ok (b, rest'') =>
                  match expectSym rest'' ")" with
                  | .error e => .error e
                  | .ok rest''' =>
                      match parseBlock n rest''' arrays with
                      | .error e => .error e
                      | .ok (body, rest4) => .ok (.while 0 b body, rest4)
      | .sym "{" :: _ => parseBlock n toks arrays
      | .ident name :: rest =>
          match rest with
          | .sym ":=" :: rest' =>
              match parseExpr n rest' arrays with
              | .error e => .error e
              | .ok (e, rest'') =>
                  match expectSym rest'' ";" with
                  | .error e => .error e
                  | .ok rest3 => .ok (.assign 0 name e, rest3)
          | .sym "[" :: rest' =>
              match parseExpr n rest' arrays with
              | .error e => .error e
              | .ok (i, rest'') =>
                  match expectSym rest'' "]" with
                  | .error e => .error e
                  | .ok rest3 =>
                      match expectSym rest3 ":=" with
                      | .error e => .error e
                      | .ok rest4 =>
                          match parseExpr n rest4 arrays with
                          | .error e => .error e
                          | .ok (v, rest5) =>
                              match expectSym rest5 ";" with
                              | .error e => .error e
                              | .ok rest6 =>
                                  match lookupArr arrays name with
                                  | some a => .ok (.store 0 a i v, rest6)
                                  | none => .error s!"unknown array {name}"
          | _ => .error "expected := or [ after identifier"
      | _ => .error "expected statement"

def parseStmts : Nat → List Token → List (String × Arr × Nat) → P (List Cmd × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match toks with
      | .sym "}" :: rest => .ok ([], rest)
      | .eof :: _ => .error "unexpected end of input in block"
      | _ =>
          match parseStmt n toks arrays with
          | .error e => .error e
          | .ok (c, rest) =>
              match parseStmts n rest arrays with
              | .error e => .error e
              | .ok (cs, rest') => .ok (c :: cs, rest')

def parseBlock : Nat → List Token → List (String × Arr × Nat) → P (Cmd × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match toks with
      | .sym "{" :: rest =>
          match parseStmts n rest arrays with
          | .error e => .error e
          | .ok ([], _rest') => .error "empty block is not supported"
          | .ok (c :: cs, rest') => .ok (chain c cs, rest')
      | _ => .error "expected {"

end

def parseStatements : Nat → List Token → List (String × Arr × Nat) → P (List Cmd × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match toks with
      | .eof :: _ => .ok ([], toks)
      | _ =>
          match parseStmt n toks arrays with
          | .error e => .error e
          | .ok (c, rest) =>
              match parseStatements n rest arrays with
              | .error e => .error e
              | .ok (cs, rest') => .ok (c :: cs, rest')

def parseDecls : Nat → List Token → List (String × Arr × Nat) → P (List (String × Arr × Nat) × List Token)
  | 0, _, _ => .error "parser fuel exhausted"
  | n + 1, toks, arrays =>
      match toks with
      | .ident "array" :: rest =>
          match expectIdent rest with
          | .error e => .error e
          | .ok (name, rest') =>
              match expectSym rest' "[" with
              | .error e => .error e
              | .ok rest'' =>
                  match expectNum rest'' with
                  | .error e => .error e
                  | .ok (z, rest''') =>
                      if z < 0 then .error "negative array length"
                      else
                        match expectSym rest''' "]" with
                        | .error e => .error e
                        | .ok rest4 =>
                            match expectSym rest4 ";" with
                            | .error e => .error e
                            | .ok rest5 =>
                                if (arrays.map (fun p => p.1)).contains name then
                                  .error s!"duplicate array {name}"
                                else
                                  parseDecls n rest5 (arrays ++ [(name, arrays.length, z.toNat)])
      | _ => .ok (arrays, toks)

def numberCmd (c : Cmd) (next : Nat) : Cmd × Nat :=
  match c with
  | .skip _ => (.skip next, next + 1)
  | .assign _ x e => (.assign next x e, next + 1)
  | .store _ a i v => (.store next a i v, next + 1)
  | .assert _ b => (.assert next b, next + 1)
  | .ite _ b t e =>
      let (t', n1) := numberCmd t (next + 1)
      let (e', n2) := numberCmd e n1
      (.ite next b t' e', n2)
  | .while _ b body =>
      let (body', n1) := numberCmd body (next + 1)
      (.while next b body', n1)
  | .seq a b =>
      let (a', n1) := numberCmd a next
      let (b', n2) := numberCmd b n1
      (.seq a' b', n2)

def parse (src : String) : P Program :=
  match lex (src.length + 1) src.toList with
  | .error e => .error e
  | .ok toks =>
      match parseDecls (toks.length + 1) toks [] with
      | .error e => .error e
      | .ok (arrays, rest) =>
          match parseStatements (rest.length + 1) rest arrays with
          | .error e => .error e
          | .ok (cmds, rest') =>
              match rest' with
              | .eof :: _ =>
                  match cmds with
                  | [] => .error "empty program is not supported"
                  | c :: cs =>
                      let (body', _) := numberCmd (chain c cs) 0
                      .ok { body := body', arrays := (arrays.map (fun p => p.2.2)).toArray }
              | _ => .error "unexpected tokens after program"

end ImpParser

end CertCore
