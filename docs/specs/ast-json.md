# Canonical AST JSON (M4.5a)

`program_hash` is SHA-256 of the exact UTF-8 bytes of this canonical JSON
document. It is emitted by the trusted frontend (`CertCore.AstJson`) and must be
reproduced byte-for-byte by the Haskell mirror at M5.1.

Emit it with:

```console
$ lake exe certcore ast <program.imp>
```

The command writes only the canonical JSON bytes to stdout; `certcore hash
<program.imp>` prints the matching `program_hash`.

Rules:

- compact JSON, no insignificant whitespace;
- object keys in the order shown below (lexicographically sorted); the canonical
  byte renderer (`CertCore.Json.renderBytes`) sorts object keys itself, so the
  order is independent of construction order;
- integers only; program points and array numbers are decimal integers;
- `arrays` is in declaration order;
- no certificate or hash content is inside the AST.

## Top level

```json
{"arrays":[],"body":<cmd>}
```

## Expressions

| Form | JSON |
|---|---|
| `const n` | `{"kind":"const","value":n}` |
| `var x` | `{"kind":"var","name":"x"}` |
| `l + r` | `{"kind":"add","left":L,"right":R}` |
| `l - r` | `{"kind":"sub","left":L,"right":R}` |
| `l * r` | `{"kind":"mul","left":L,"right":R}` |
| `l / r` | `{"kind":"div","left":L,"right":R}` |
| `a[i]` | `{"array":a,"index":I,"kind":"read"}` |
| `len(a)` | `{"array":a,"kind":"len"}` |

## Conditions

| Form | JSON |
|---|---|
| `l OP r` | `{"kind":"cmp","left":L,"operator":"op","right":R}` |
| `!b` | `{"kind":"not","operand":B}` |
| `l && r` | `{"kind":"and","left":L,"right":R}` |
| `l \|\| r` | `{"kind":"or","left":L,"right":R}` |

`op` is one of `eq`, `ne`, `lt`, `le`, `gt`, `ge`.

## Commands

| Form | JSON |
|---|---|
| `skip` at `p` | `{"kind":"skip","point":p}` |
| `x := e` at `p` | `{"expression":E,"kind":"assign","point":p,"variable":"x"}` |
| `a[i] := v` at `p` | `{"array":a,"index":I,"kind":"store","point":p,"value":V}` |
| `assert b` at `p` | `{"kind":"assert","point":p,"predicate":B}` |
| `if b {t} else {e}` at `p` | `{"condition":B,"else":E,"kind":"ite","point":p,"then":T}` |
| `while b {body}` at `p` | `{"body":C,"condition":B,"kind":"while","point":p}` |
| `a; b` | `{"first":A,"kind":"seq","second":B}` |

## Example

```json
{"arrays":[],"body":{"kind":"skip","point":0}}
```

Its SHA-256 is
`d2b8e8e13ff0058f87c6815e83cfa560d9b68276b8388c9258b2d7fad92fcfb8`.
