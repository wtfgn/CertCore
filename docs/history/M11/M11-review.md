# CertCore — Interim Review at M11

| | |
|---|---|
| Reviewed | 2026-12-01 |
| Branch / commit | `fix/hardening` @ `c1089a9` |
| Base | `main` @ `fa0d6cb` / tag `m10` |
| Scope | M11.1–M11.5 |
| Build | ✅ 67 jobs |
| Tests | ✅ 40/40 |
| Mutation fuzz | ✅ 10,000; 0 accepts; 0 crashes |
| Axiom gate | ✅ `check_sound` = `[propext, Quot.sound]` |
| Verdict | **M11 exit conditions met; M11.3 closed by a dynamic benchmark + inline pass.** |

## 1. What M11 delivered

| Subtask | Status | Evidence |
|---|---|---|
| M11.1 fuzz triage | **complete** | `triage_mutations.py`; 0 accepts / 0 crashes; no regression entries |
| M11.2 adversarial decoder | **complete for the listed shapes** | `Tests/AdversarialDecode.lean`; 12 hostile cases rejected |
| M11.3 `ble` performance | **complete: dynamic benchmark + inline pass** | ~13.11→11.77 ns/check `ble`; no `UInt64` refactor |
| M11.4 axiom audit in CI | **complete** | exact `check_sound` footprint gate |
| M11.5 TCB finalized | **complete** | `docs/TCB.md` now includes `isBot`, bot-edge rule, `check-batch` |

## 2. M11.1 — fuzz triage

- 10,000 deterministic mutations (seed 2026):
  - **0 accepts**;
  - **0 crashes**;
  - 1,600 semantic rejects, 8,400 malformed.
- `bench/triage_mutations.py` reads `mutation.csv`, writes
  `mutation_triage.csv`, and fails if accepts or crashes are nonzero.
- There is therefore no named regression case to add.

### Finding M11-F1 — regression automation is a gate, not a capture mechanism

The triage CSV hardcodes `regressions: 0`; the fuzzer does not automatically
persist an accepted/crash certificate. If a future run finds one, CI fails, but a
human must add the raw case under `bench/regressions/`. This is acceptable for
M11.1’s zero-finding result, but the capture step should be automated before the
fuzzer becomes a long-running service.

## 3. M11.2 — adversarial decoder tests

Twelve JSON mutations, all rejected:

- huge/negative/zero label counts;
- huge/negative points;
- duplicate state key;
- non-array `states`;
- unknown array cell, huge array index;
- duplicate variable key;
- nested JSON where an interval is expected;
- wrong 64-character hash.

### Finding M11-F2 — “huge arrays” is not a real array program

The current fixture’s program has no arrays, so the “huge array cell” case
exercises the unknown-array path, not a large declared array or a large state
array. Add a positive-length array fixture with a huge `mem` key and a huge
`states` array before claiming broad resource-exhaustion coverage.

### Finding M11-F3 — cycles are not representable

The certificate format has no references, so “cyclic refs” cannot occur. The
test correctly uses nested/incorrect JSON as a stand-in; this should be stated
as a format property, not as a tested cycle check.

## 4. M11.3 — performance

Closed as a dynamic benchmark plus an inline pass (no `UInt64`).

Compiled Lean benchmark with runtime-selected intervals, 50M calls × 10 runs,
median ns/check:

| Variant | `ble` | `bleAbs` |
|---|---:|---:|
| Control (no inline) | 13.1097 | 54.4085 |
| Inline | **11.7741** | **52.7294** |
| Change | −10.2% | −3.1% |

The original constant-input benchmark (~1.1 ns) was superseded because the
compiler could fold the constant comparison. The dynamic benchmark confirms the
inline improvement.

- `I32` is `Int` + range proof; `ble` compares `I32.val` endpoints.
- A `UInt64` refactor would touch `I32` construction, arithmetic proofs,
  interval endpoint proofs, transfer/array proofs, fixtures and audit.
- No measured hotspot justifies that refactor; M10.4 checker medians are flat.
- Raw data: `bench/results/ble_dynamic_control10.csv`,
  `ble_dynamic_after10.csv`; the constant-input CSVs are retained as the
  superseded experiment.

## 5. M11.4 — axiom audit in CI

`bench/check_axiom_footprint.py` runs the audit and extracts:

```text
'CertCore.check_sound' depends on axioms: [propext, Quot.sound]
```

It fails if the footprint changes or if `sorryAx`/`Classical.choice` appears.
The old broad audit remains; this is the exact T5 gate.

### Finding M11-F4 — one theorem is pinned exactly

Only `check_sound` is checked for exact equality; the other audit lines are
protected by the broader “no forbidden axiom” check, not by exact footprints.
That matches M11.4’s wording, but adding a new trusted theorem requires updating
the audit list, not just this script.

## 6. M11.5 — TCB

`docs/TCB.md` is one page and now includes:

- `CertDomain.isBot`/`isBot_sound` as trusted;
- the bot-aware edge rule and T5 case split;
- `check-batch` as a CLI wrapper with no new verdict logic;
- the exact axiom gate;
- Haskell analyzer/fuzzer/plot outside the TCB.

### Finding M11-F5 — TCB is at the page limit

The doc is ~93 lines including M10 additions. Further trusted components should
not be appended indefinitely; split an appendix if it grows.

## 7. Gate evidence

```console
$ lake build
Build completed successfully (67 jobs)

$ lake env lean lean/Tests/AdversarialDecode.lean
# exit 0

$ python bench/fuzz_certs.py --count 10000 --seed 2026
ok: 10000 mutations, 0 accepts, 1600 rejects, 8400 malformed (seed 2026)

$ python bench/triage_mutations.py
ok: 10000 mutations, 0 accepts, 0 crashes, 0 regression entries

$ python bench/check_axiom_footprint.py
ok: check_sound axiom footprint [propext, Quot.sound]
```

Lean tests: **40/40**. No CI changes were made in this review.

## 8. Verdict and recommendation

**M11 exit is met; M11.3 is closed by a dynamic benchmark and inline pass.**

Recommended:

1. Merge the M11.3 benchmark/inline commit after this review.
2. Add the true array-heavy adversarial case and, if the fuzzer becomes
   long-running, automatic accepted/crash capture.
3. Keep the `UInt64` refactor out unless a future full-checker profile shows
   endpoint comparison dominating; dynamic `ble` is ~12 ns/check.
