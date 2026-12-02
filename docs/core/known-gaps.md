# known-gaps

Anything in the trusted tree that is not proved, or is proved only under a
stated limitation, is recorded here. `main` never carries an undocumented gap.

## Trusted-tree status

- No `sorry` in the trusted tree; `lake build` and the 40/40 tests pass.
- `check_sound` and `run_sound` both have axiom footprint
  `[propext, Quot.sound]`; the exact `check_sound` gate is CI-enforced.
- T1–T6, T9 and T10 are proved. T3 is proved in the **edge-annotated**
  `runEdges` form; the plan's literal `run n` statement is not definable because
  `run` erases branch choice.
- T7 (reduced product) and T8 (`encode_accepts`) are **post-month**.

## Deferred theorems

- **T7 — reduced product.** No reduction or certificate hint recording is
  implemented. T6 product soundness is proved.
- **T8 — `encode_accepts`.** There is no invariant type, `encode`,
  `IsPostFixpoint`, or `InvariantEntailsSafety`. `CertJson.encode` is only the
  wire encoder. A real T8 needs an invariant/certificate pipeline proof, not a
  wrapper around T5. It is not needed for soundness.

## Measured frontier limitation

The M10 artifact certifies **12 unique programs out of 30** (31/90
configurations). The ten safe programs never certified at any depth are listed
in `M10.5.md`; the causes are interval widening, array-content loss and
multiplication precision. The original DoD asked for ≥25/30 unique; that line was
explicitly amended in `M12-DoD.md`, not reclassified.

## Standing limitations

- **Arithmetic transfer collapses to `top` on endpoint overflow**, and
  multiplication/division are `top` at M2.8. This is precision, not soundness:
  T4c is proved for the conservative transfer and accepted executions separately
  rule out overflow. Store transfer sets the written array to `top`; finer
  array-content transfer is precision work.
- **`entails` is conservative.** It handles constants, variables, `+`/`-`,
  exact `len` for in-support arrays, comparisons and Boolean structure; `*`, `/`
  and array reads are declined. A safe program needing those is rejected, not
  accepted unsoundly.
- **T4 is interval-only.** Product soundness is generic (T6), but no second
  safety-proving domain is evaluated. Octagons are post-month.
- **C3 is routing-only.** The label frontier measures branch-history
  routing/bookkeeping, not a production `D × Flat(K)` product path. The product
  carrier exists; the C3 claim is narrowed in `M9-F1A-design.md`.
- **Label partitions are finite.** Branch-history-depth schemes are the
  supported partitions; user-supplied partition functions are not accepted.
- **Unsafe certificates are out of scope.** The protocol proves safety; it does
  not produce counterexample certificates.
- **Parser limitations.** Empty programs/blocks and `if` without `else` are not
  in the surface grammar; synthetic skip points were removed because they
  changed source point numbering and `program_hash`.
- **Mutation fuzzing is distribution-bound.** 8,400/10,000 mutations are
  malformed/hash/structural; 1,600 reach the semantic checker. Zero accepts is
  evidence over that distribution, not a universal robustness proof.
- **Timing is coarse.** Frontier times are one run per configuration including
  process startup; `ble` is a separate microbenchmark. No confidence intervals.
- **Paper is not venue-formatted.** The 8-page target is an estimate
  (~3,915 words plus tables), not a typeset result.
