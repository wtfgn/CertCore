# CertCore — M4 review fixes

This document records the fixes applied after [`M4-review.md`](M4-review.md).
The M4 branch was not merged while the review was open; these changes are on
`feat/certificate-json`.

## Verdict

All actionable findings from the M4 interim review are addressed:

- T10 now includes `program_hash` binding, and the decoder rejects a mismatch as
  a typed `Diagnostic.hashMismatch`.
- The encoder can no longer emit branch-history bytes the decoder rejects.
- JSON strings accept UTF-8, `\uXXXX`, and surrogate pairs.
- The parser no longer invents skip points; unsupported point-free syntax is
  rejected explicitly.
- CLI file errors are total and hash mismatch is a typed diagnostic.
- Negative CLI exit codes and UTF-8 strings are in CI/tests.
- Format, theorem, parser and known-gap docs are updated.

The remaining deliberate restrictions are listed at the end.

## Fixes

### F1 — T10 now binds the program hash

Before:

```lean
theorem decode_sound ... : c.wellFormed p = true
```

After:

```lean
def WellFormedCert (p : Program) (c : Certificate Interval.Abs) : Prop :=
  c.wellFormed p = true ∧
    strEq c.programHash (AstJson.programHash p) = true

theorem decode_sound ... : WellFormedCert p c
```

`decode` now has a `finish` gate:

1. compare `c.programHash` with `AstJson.programHash p` using the choice-free
   byte-string equality (`strEq`);
2. on mismatch return `Diagnostic.hashMismatch`;
3. otherwise apply the M3 shape gate and return the certificate.

The proof remains clean:

```text
'CertCore.CertDecode.decode_sound' depends on axioms: [propext, Quot.sound]
```

Because `AstJson.programHash` is used in the theorem statement, its renderer was
switched from `JValue.render` (classical `String` operations) to a new
choice-free `JValue.renderBytes`. The byte renderer reproduces the pinned AST
hashes exactly.

### F2 — encoder rejects non-flat labels

`CertJson` now exposes:

```lean
def encode? (p : Program) (c : Certificate Interval.Abs) : Option JValue
```

`encode?` succeeds only when:

- `c.labels = 1` (the M3/M4 flat scheme);
- `programHash` is 64 lowercase hex characters.

`labelsJson` emits only `{"kind":"flat","size":1,"scheme":"none"}`; the
`branch-history` branch is gone. The compatibility `encode` wrapper renders
`null` for an invalid certificate instead of emitting a seemingly valid
certificate. The decoder still rejects `labels > 1` until M9.3.

Tests:

- `CertJson.encode?` returns `none` for labels 2 and for `"zz…"` hash;
- `CertJson.encode` on labels 2 renders `"null"`;
- the round-trip tests use the program’s real hash.

### F3 — UTF-8 and `\u` strings

`JValue.parse` now accepts:

- raw UTF-8 two-, three- and four-byte sequences (with overlong, surrogate and
  out-of-range checks);
- `\uXXXX` escapes, including surrogate pairs.

The string parser carries explicit fuel, so the new decoding remains total and
T10 stays choice-free. Raw invalid UTF-8, lone surrogates and malformed escapes
are rejected as malformed.

Tests in [`Tests/JsonUtf8.lean`](../../../lean/Tests/JsonUtf8.lean):

```text
"λ", "\u03bb", "a\u00e9b", "\ud83d\ude00" accepted
"\ud800", "\udc00" rejected
```

`docs/known-gaps.md` no longer records an ASCII-only JSON limitation.

### F4 — parser does not invent points

`ImpParser` no longer inserts `.skip 0` for empty blocks or `.skip` for a missing
`else`. It rejects:

- an empty program;
- an empty block;
- `if` without `else`.

This keeps source point numbering and `program_hash` honest. A point-free `Cmd`
constructor can lift the restriction later; until then the frontend says so
explicitly instead of silently changing the AST.

Tests pin the three rejections (`Tests/ImpParser.lean`), and
`docs/imp-syntax.md` documents the restriction.

### F5 — total CLI file handling and typed hash errors

`Cli.readFile?` catches `IO.FS.readFile` failures and returns an `Except`. The
CLI now prints:

```text
malformed program: cannot read file: ...
malformed certificate: hashMismatch detail=program_hash does not match the program
```

and exits 2 in both cases. The separate string-based hash comparison was removed;
the decoder’s typed `Diagnostic.hashMismatch` is the single source of truth.

Verified:

| Input | Exit |
|---|---|
| golden pair | 0, `accept` |
| bad edge | 1, `reject: edge point=1 label=0` |
| wrong hash | 2, typed `hashMismatch` |
| missing file | 2, `cannot read file` |
| malformed program | 2 |

### F6 — negative CLI and UTF-8 CI

CI now covers:

- CLI accept on the golden pair;
- CLI edge reject (exit 1);
- CLI hash mismatch (exit 2);
- CLI malformed program (exit 2);
- CLI missing file (exit 2);
- `Tests/JsonUtf8.lean`.

New fixtures:

- `examples/golden-bad-edge.cert.json`
- `examples/golden-bad-hash.cert.json`
- `examples/golden-bad.imp`

### F7 — encoder metadata validation

`encode?` checks labels and the hash shape. Invalid certificates are not emitted
as valid-looking JSON; the compatibility wrapper yields `null`. The encoder still
does not prove that the hash equals the program hash; it is a metadata/serializer
path, and the decoder/CLI performs the binding check.

### F8/F9 — audit and docs

- Audit still reports `[propext, Quot.sound]` for `check_sound` and
  `decode_sound`.
- `THEOREMS.md` T10 now states `WellFormedCert` including hash binding.
- `certificate-v1.md` says the decoder, not the checker, performs the hash gate
  and that T10 includes it.
- `imp-syntax.md` documents the parser’s point-free restriction.
- `known-gaps.md` removes the ASCII limitation and records the flat-label and
  parser restrictions.
- `TCB.md` records the hash-bound decoder.

## Verification snapshot

| Check | Result |
|---|---|
| `lake build` | 55 jobs |
| Lean tests | 34/34 |
| `sorry` gate | clean |
| `Audit.lean` | clean |
| T10 axioms | `[propext, Quot.sound]` |
| CLI golden | accept, exit 0 |
| CLI edge | exit 1 |
| CLI hash/missing/malformed | exit 2 |

Run:

```console
$ lake build
$ lake env lean lean/Tests/JsonUtf8.lean
$ lake exe certcore check examples/golden.imp examples/golden.cert.json
accept
```

## Remaining deliberate restrictions

1. **Flat labels only (M9.3).** The decoder and checker reject `labels > 1`;
   `encode?` refuses to produce such a certificate.
2. **No point-free `Cmd`.** Empty programs/blocks and `if` without `else` are
   rejected by the M4.5a parser until the AST gains a point-free empty command.
3. **Hash collision resistance is not a soundness assumption.** SHA-256 is a
   mismatch detector; T5 still validates every obligation against the real
   program.
4. **The `.imp` lexer is ASCII-identifier based** as specified by
   `imp-syntax.md`; JSON string contents are now full UTF-8.
5. **The M4 encoder is a serializer, not the analyzer.** The Haskell analyzer’s
   canonical writer must reproduce `docs/ast-json.md` byte-for-byte at M5.1.
