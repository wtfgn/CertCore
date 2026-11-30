import CertCore.Sha256
import CertCore.Json

/-!
# `CertCore.AstJson` — trusted

The canonical AST JSON used for `program_hash` (M4.5a). The schema is documented
in `docs/ast-json.md`; object keys are emitted in lexicographic order, arrays use
declaration order, and there is no whitespace.

`program_hash` is SHA-256 of the exact UTF-8 bytes of `JValue.render
(programJson p)`.
-/

namespace CertCore

namespace AstJson

def str (s : String) : JValue := .string s

def arr (n : Nat) : JValue := .int (Int.ofNat n)

def exprJson : Expr → JValue
  | .const n => .object [("kind", str "const"), ("value", .int n.val)]
  | .var x => .object [("kind", str "var"), ("name", str x)]
  | .add l r =>
      .object [("kind", str "add"), ("left", exprJson l), ("right", exprJson r)]
  | .sub l r =>
      .object [("kind", str "sub"), ("left", exprJson l), ("right", exprJson r)]
  | .mul l r =>
      .object [("kind", str "mul"), ("left", exprJson l), ("right", exprJson r)]
  | .div l r =>
      .object [("kind", str "div"), ("left", exprJson l), ("right", exprJson r)]
  | .read a i =>
      .object [("array", arr a), ("index", exprJson i), ("kind", str "read")]
  | .len a => .object [("array", arr a), ("kind", str "len")]

def cmpJson : CmpOp → String
  | .eq => "eq"
  | .ne => "ne"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"

def bexpJson : BExp → JValue
  | .cmp op l r =>
      .object [("kind", str "cmp"), ("left", exprJson l),
        ("operator", str (cmpJson op)), ("right", exprJson r)]
  | .not b => .object [("kind", str "not"), ("operand", bexpJson b)]
  | .and l r =>
      .object [("kind", str "and"), ("left", bexpJson l), ("right", bexpJson r)]
  | .or l r =>
      .object [("kind", str "or"), ("left", bexpJson l), ("right", bexpJson r)]

def cmdJson : Cmd → JValue
  | .skip p => .object [("kind", str "skip"), ("point", arr p)]
  | .assign p x e =>
      .object [("expression", exprJson e), ("kind", str "assign"),
        ("point", arr p), ("variable", str x)]
  | .store p a i v =>
      .object [("array", arr a), ("index", exprJson i), ("kind", str "store"),
        ("point", arr p), ("value", exprJson v)]
  | .assert p b =>
      .object [("kind", str "assert"), ("point", arr p), ("predicate", bexpJson b)]
  | .ite p b t e =>
      .object [("condition", bexpJson b), ("else", cmdJson e),
        ("kind", str "ite"), ("point", arr p), ("then", cmdJson t)]
  | .while p b body =>
      .object [("body", cmdJson body), ("condition", bexpJson b),
        ("kind", str "while"), ("point", arr p)]
  | .seq a b =>
      .object [("first", cmdJson a), ("kind", str "seq"), ("second", cmdJson b)]

def programJson (p : Program) : JValue :=
  .object [("arrays", .array ((p.arrays.toList).map (fun n => arr n))),
    ("body", cmdJson p.body)]

def programHash (p : Program) : String :=
  Sha256.hex (JValue.renderBytes (programJson p))

end AstJson

end CertCore
