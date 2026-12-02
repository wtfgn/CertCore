# CertCore — Interim Review at M4

| | |
|---|---|
| Reviewed | 2026-11-27 |
| Milestone | **M4 — certificate wire format** |
| Branch / commit | `feat/certificate-json` @ `c391930` (`M4.5b: certcore check CLI and golden pair`) |
| Build | `lake build` green, 55 jobs |
| Tests | 33/33 green, including `CertJson`, `CertDecode`, `CertRoundTrip`, `ImpParser`, `AstJson` |
| `sorry` | none in `lean/` |
| Axioms | `check_sound` and `decode_sound`: `[propext, Quot.sound]` |
| CLI | `certcore check examples/golden.imp examples/golden.cert.json` → `accept`, exit 0 |
| Merge state | 7 commits ahead of `main` (`aac3f4e`, tagged `m3`); unmerged, unpushed |
| Verdict | **M4 is functional and the decoder/T10 path is clean, but the wire/parser contracts are not yet coherent enough to call M4 closed.** T10 proves structural shape, not program-hash binding; the encoder can emit branch-history labels the decoder rejects; the parser invents skip points for empty blocks/if-without-else; the CLI throws on missing files instead of exiting 2. None is a T5 soundness hole, but each changes the format/CLI contract. |

This review is based on reading every M4 source and test file, the certificate
and AST-format documents, building the tree, running all 33 tests, checking
`#print axioms` for `check_sound` and `decode_sound`, and exercising the CLI on
accepting, rejecting, hash-mismatched, malformed and missing-file inputs. No Lean
source was changed while writing this review; only this document and the README
docs-index entry are new.

---

## 0. Executive summary

- **The decoder is genuinely total and strict.** `JValue.parse` is a fuel-bound
  byte parser; `CertDecode.decode` rejects malformed JSON, unknown fields,
  duplicate keys, bad intervals, unknown variables/arrays, out-of-range
  points/labels, halt-row states, entry-key duplicates and malformed hashes.
  The 15-case table is a real adversarial table, not a happy-path test.
- **T10 is proved, but its predicate is weaker than the format.** `decode_sound`
  concludes `c.wellFormed p = true`, the M3 structural predicate. It does **not**
  include `c.programHash = AstJson.programHash p`; the CLI checks that
  separately. So a successful decode does not by itself imply the certificate is
  bound to the program named in its hash.
- **M4.1 and M4.2 disagree about labels.** `CertJson.labelsJson` emits
  `branch-history` for `labels > 1`, while `CertDecode.decodeLabels` rejects
  every `size > 1` as “M3 decoder supports only the flat one-label scheme”.
  The encoder can therefore produce a certificate the provided decoder refuses.
- **The `.imp` parser is total and fixture-correct, but it changes point
  numbering for omitted syntax.** An empty block becomes
  `.skip 0`; an `if` without `else` becomes `.ite … (.skip 0)`. Source point
  assignment gains a skip point that no source atomic command owns, and the AST
  hash changes accordingly. I reproduced both.
- **The CLI accepts the golden pair and rejects the obvious lies, but its file
  error path is not total.** `IO.FS.readFile` throws on a missing file; the
  process exits 1 (uncaught exception), not 2. Hash mismatch is printed as a
  string rather than a typed `Diagnostic.hashMismatch`.
- **The good news:** no soundness bug was found. T5 still holds for the checked
  certificates, T10 is choice-free, the decoder is total, the wire round-trip is
  stable for the covered shapes, and the parser reproduces the three fixtures
  exactly.

**Bottom line.** M4 has the pieces: encoder, total decoder, T10, round-trip,
frontend parser, canonical hash, CLI. It is not yet a coherent wire/frontend
contract. Fix the T10-hash relationship, the label mismatch, the synthetic
point behavior, and the CLI failure contract before merging; the parser fixture
and decoder table give a solid base.

---

## 1. What M4 actually delivers

| Subtask | Delivered | Evidence |
|---|---|---|
| M4.1 encode | canonical JSON AST + interval encoder; `programHash` field | `Json.lean`, `CertJson.lean`, `CertJson.lean` tests |
| M4.2 decode | total JSON parser and certificate decoder; strict fields/ranges | `CertDecode.lean`, 15 malformed cases |
| M4.3 T10 | `decode_sound`; M3 shape gate | `CertDecode.lean`, audit |
| M4.4 round-trip | canonical wire round-trip for normal/top/bot/mem | `CertRoundTrip.lean` |
| M4.5a parser | fuel-bound `.imp` parser; fixtures | `ImpParser.lean`, `ImpParser.lean` tests |
| M4.5a hash | SHA-256 + canonical AST JSON + schema | `Sha256.lean`, `AstJson.lean`, `ast-json.md` |
| M4.5b CLI | `certcore check`; 0/1/2; golden pair | `Cli.lean`, `examples/golden.*` |

The M4.5 split was necessary: the original 0.5-day slot did not account for a
parser, a canonical AST schema, or SHA-256. The split is reflected in the commit
sequence (`d29fd64`, `70911f8`, `c391930`).

---

## 2. Strengths

1. **The decoder is strict in the right places.** Unknown fields, duplicate
   object keys, explicit-top intervals, inverted bounds, bot-with-extra-fields,
   unknown vars/arrays, halt rows, entry repetition and duplicate state keys are
   all rejected.
2. **T10 is choice-free.** The byte-based JSON parser and byte-wise string
   equality avoid Lean’s classical `String.toList`/`String` equality path; the
   audit line is `[propext, Quot.sound]`.
3. **The wire round-trip is covered.** Normal, top/bot and `mem` certificates
   survive `encode → decode → encode` with identical canonical bytes.
4. **The parser is fixture-exact.** `safe.imp`, `div-zero.imp` and
   `array-overflow.imp` parse to the hand-written `Program` values, plus
   `if`/`else`, arrays and `len`.
5. **Hash primitives are pinned.** Empty-string and `"abc"` SHA-256 vectors,
   canonical AST bytes and program hashes are tests, not assumptions.
6. **The CLI works on the promised golden pair** and returns distinct 0/1/2
   codes for the main paths.

---

## 3. Findings

### M4-F1 (High) — T10 does not bind the certificate to its program hash

The theorem is:

```lean
theorem decode_sound (p : Program) (s : String) (c : Certificate Interval.Abs)
    (h : decode p s = .ok c) : c.wellFormed p = true
```

`Certificate.wellFormed` covers labels/points/entry/array size/entry cell/halt
row. It does **not** mention `program_hash`. `decode` checks that the field is
64 lowercase hex characters, but it does not compare it with
`AstJson.programHash p`; the CLI performs that comparison separately.

Consequences:

- a successfully decoded certificate with the **wrong** `program_hash` satisfies
  T10 as stated;
- `Diagnostic.hashMismatch` is defined but never produced by the decoder;
- the certificate-v1 hash obligation is outside the theorem named for
  well-formedness.

**Recommendation.** Decide the contract deliberately:

- extend the decoder’s well-formedness predicate with
  `programHash = AstJson.programHash p`, and prove `decode_sound` for it; or
- state T10 explicitly as *structural* well-formedness and add a separate
  hash-binding lemma/CLI obligation.

The current `wellFormed` name invites the stronger reading.

### M4-F2 (Medium) — encoder and decoder disagree about multi-label certificates

`CertJson.labelsJson`:

```lean
("scheme", .string (if c.labels = 1 then "none" else "branch-history"))
```

But `CertDecode.decodeLabels`:

```lean
else
  bad "M3 decoder supports only the flat one-label scheme"
```

So `encode` can emit a `labels: 2, scheme: branch-history` certificate that
`decode` rejects. The M3 checker also requires `labels = 1`; M9.3 owns the real
label update. This is a three-way contract mismatch.

**Recommendation.** Until M9.3 either:

- reject `labels ≠ 1` in the encoder and keep the decoder strict; or
- make the decoder accept the same branch-history descriptors and let the
  checker reject them at the M3 gate with a clear diagnostic.

Add a round-trip test at the boundary. The current round-trip only uses
`labels = 1`.

### M4-F3 (Medium) — the JSON decoder is ASCII-only

`JValue.parseStringGo` rejects every raw byte with `c.toNat ≥ 128`; it also
rejects `\uXXXX` escapes. v1 says strings are UTF-8. Certificate variable names
and the program hash are ASCII today, so the fixtures pass, but a valid
certificate with a non-ASCII variable name is rejected as malformed.

This is documented in `known-gaps.md`, and it is a deliberate choice to keep the
T10 path choice-free. It is still a **format conformance** limitation, not just
a precision choice.

**Recommendation.** Implement a total UTF-8 decoder for string contents (and
`\u` if accepted), or make the format explicitly ASCII for identifiers. Do not
leave the wire spec saying UTF-8 while the decoder requires ASCII.

### M4-F4 (Medium) — the `.imp` parser invents skip points

An `if` without `else` parses as:

```text
x := 0;
if (x < 3) { y := 1; }
```

→

```lean
.seq (.assign 0 "x" 0)
  (.ite 1 (x < 3) (.assign 2 "y" 1) (.skip 3))
```

An empty block parses as `.skip 0` and receives a point (for `while`, the body
becomes `.skip 1`). Source point assignment says every atomic command and branch
gets a point in source pre-order; an omitted `else` or empty block is not a
source atomic command. The AST hash includes the synthetic point, and the M5
mirror will disagree unless it copies this choice.

**Recommendation.** Choose one and document it:

- represent missing/empty blocks with a point-free command (requires a small
  `Cmd` addition or an explicit frontend convention), or
- reject empty blocks / if-without-else until the representation is settled, or
- document the synthetic skip as part of the frontend contract and test it.

Do not leave it implicit; `program_hash` depends on the choice.

### M4-F5 (Medium) — CLI file errors and hash diagnostics are not total/typed

- `IO.FS.readFile` is called without a handler. A missing program file produces
  `uncaught exception: no such file or directory`, exit 1, not exit 2.
- Hash mismatch is printed as a plain string:

  ```text
  reject: hashMismatch (certificate program_hash does not match the program)
  ```

  but `Diagnostic.hashMismatch` is a value in the trusted type. The CLI contract
  says malformed input exits 2, and a hash mismatch is a certificate-level
  rejection; the current path bypasses the typed diagnostic and uses exit 2.

**Recommendation.** Wrap file reads in a typed CLI error path (exit 2,
`Diagnostic.malformed` for unreadable input), and decide whether hash mismatch
is exit 2 (malformed/binding failure) or a typed `hashMismatch` diagnostic at
exit 1/2. Add tests for both.

### M4-F6 (Low/Medium) — CLI negative paths are not in CI

CI runs the golden accept path only. The decoder malformed table is strong, but
the CLI’s own exit-code contract is not exercised for:

- semantic reject (exit 1);
- malformed certificate (exit 2);
- hash mismatch (currently exit 2);
- missing file / usage (currently exit 1/2 inconsistently).

**Recommendation.** Add a small shell test block that asserts the four exit
codes and the diagnostic prefixes.

### M4-F7 (Low) — encoder metadata is trusted to be valid

`CertJson.encode` writes `c.programHash` verbatim and chooses a label scheme from
`labels` without checking either. The encoder is a test/metadata path, not the
untrusted analyzer, so this is not a soundness hole. It does make the encoder
able to produce bytes the decoder rejects (see M4-F2 and invalid hashes).

**Recommendation.** Either validate before encoding or name the encoder
`encodeUnchecked` for tests and keep the canonical emitter on the Haskell side.

### M4-F8 (Low) — T10/T5 are clean, but the new modules have no audit entry

`Audit.lean` includes `check_sound` and `decode_sound`, both clean. The CLI,
parser, SHA-256 and AST encoder are not theorem-bearing, so this is acceptable;
if any of them later acquire a soundness contract, they need an audit line.

### M4-F9 (Low) — documentation drift after the M4.5 split

- `known-gaps.md` documents ASCII-only strings, but `certificate-v1.md` still
  says UTF-8 strings.
- The M4 roadmap still calls M4.5 a 0.5-day CLI; the actual split is three
  commits plus a frontend parser/hash.
- `README` status is now M4 complete, but the `certificate-v1` compatibility
  decision is only in a blockquote.

**Recommendation.** Update the wire spec to state the ASCII limitation or
implement UTF-8; update the roadmap/M4 status to match the split.

---

## 4. Reproductions

### 4.1 If-without-else synthetic point

```lean
#eval ImpParser.parse "x := 0; if (x < 3) { y := 1; }"
```

produces `.ite 1 … (.assign 2 …) (.skip 3)`: the missing `else` has a synthetic
skip at point 3. A `while` with an empty block similarly produces `.skip 1`.

### 4.2 Missing file is not a clean exit 2

```text
lake exe certcore check scratch/does-not-exist.imp examples/golden.cert.json
→ uncaught exception: no such file or directory (error code: 4058), exit 1
```

### 4.3 CLI golden pair

```text
lake exe certcore check examples/golden.imp examples/golden.cert.json
→ accept, exit 0
```

A corrupted edge state exits 1 with `reject: edge point=1 label=0`; a corrupted
hash exits 2 with the string `reject: hashMismatch …`; a malformed `.imp` exits
2 with `malformed program: expected expression`.

---

## 5. What is not a bug

- **T5 is still sound.** `check_sound` is untouched; `[propext, Quot.sound]`.
- **The decoder is the intended trusted boundary.** It is total; `Array.set!`
  is bounds-checked by the decoder’s point/label tests, and all parser recursion
  is fuel-bounded.
- **ASCII-only parsing is deliberate**, not accidental: it keeps T10
  choice-free. It is a conformance limitation, not a crash.
- **The SHA-256 implementation is not a proof of SHA-256.** The project uses the
  hash as a mismatch detector; a collision does not weaken T5.
- **The M4.5 split is correct.** The original 0.5-day estimate did not include a
  parser, AST schema or hash.

---

## 6. Recommended order before merge

1. **M4-F2/M4-F4 first:** make labels and parser point behavior consistent;
   these affect the wire and AST hash.
2. **M4-F1:** extend `WellFormedCert` with the hash binding or state T10 as
   structural only.
3. **M4-F5/F6:** total CLI file handling and negative-path CI.
4. **M4-F3:** decide UTF-8 vs ASCII in the format, not just in `known-gaps`.
5. Re-run build, 33+ tests, audit, CLI accept/reject/malformed and merge/tag M4.

---

## 7. Review method

- Read `Json.lean`, `CertJson.lean`, `CertDecode.lean`, `Sha256.lean`,
  `AstJson.lean`, `ImpParser.lean`, `Cli.lean`, all M4 tests, the certificate and
  AST-format docs, `THEOREMS.md`, `known-gaps.md`, `TCB.md` and the M4 roadmap.
- `lake build` (55 jobs), all 33 tests, `#print axioms` for `check_sound` and
  `decode_sound`, `Audit.lean`.
- Exercised the CLI on the golden pair, a corrupted edge state, a corrupted
  hash, malformed source and a missing file.
- Reproduced the if-without-else/empty-block point behavior with `#eval`.
- No Lean source change; only this review document and the README docs-index
  entry were added.
