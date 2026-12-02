# bench/ — harness, fuzzer, plot

M5.7 adds `diff_transfer.py` (interval/state/expression differential); G2 adds
`run_g2.py` and `results/g2.csv`.
M10 builds the full harness, mutator and plot here (all outside the trusted base):

| Component | Milestone | What it does |
|---|---|---|
| Harness | M10.2 | Runs analyzer → checker, records verdict, certificate bytes, analyze/check times into CSV |
| Mutation fuzzer | M10.3 | 10 000 mutated certificates; asserts zero accepts and zero crashes |
| Plot script | M10.4 | The north-star figure: safe-programs vs certificate bytes by label depth, checker time overlaid |

Python is the chosen harness language (plan D9): it writes a certificate mutator
in an hour and — importantly — does not tempt code sharing with the Haskell
analyzer, which would blur the trust boundary.

## Data

Raw CSV is a deliverable and is checked in under `bench/results/`. The plot is
reproducible from the CSV alone; no notebook state, no manual steps.
## M11.3 ble benchmark

```console
$ lake build certcore-bench
$ python bench/bench_ble.py --runs 10 --n 50000000 --label dynamic_control10
$ python bench/bench_ble.py --runs 10 --n 50000000 --label dynamic_after10
```

Writes `results/ble_dynamic_*.csv`; the inline-pass comparison is documented in
[`../docs/history/M11/M11.3.md`](../docs/history/M11/M11.3.md).

## M11.1 mutation triage

```console
$ python bench/triage_mutations.py
```

Fails if `mutation.csv` reports any accepted mutation or crash; writes
`results/mutation_triage.csv`.

## M11.4 axiom footprint

```console
$ python bench/check_axiom_footprint.py
```

Requires `check_sound` exactly `[propext, Quot.sound]`.

## M10.5 failure analysis

```console
$ python bench/analyze_failures.py
```

Explains every rejected-safe frontier row and lists the 10 never-certified safe
programs; writes `results/failures.csv` and `results/never_certified.csv`.

## M10.4 frontier plot

```console
$ python bench/plot_frontier.py
```

Writes `results/frontier.svg` and `results/frontier_summary.csv` from the M10.2
CSV, with no plotting dependency.

## M10.3 mutation fuzzer

```console
$ python bench/fuzz_certs.py --count 10000 --seed 2026
```

Generates 10,000 mutated golden certificates and checks them through the batch
checker; writes `results/mutation.csv`. Requires zero accepts/crashes.

## M10.2 frontier harness

```console
$ python bench/run_frontier.py
```

Runs analyzer → checker over all 30 programs at depths 0/1/2; writes
`results/frontier.csv` with verdicts, bytes and wall-clock times.

## M12.3 demo

```console
$ python bench/demo.py
```

Deterministic accept/mutate/reject/audit/frontier demo; transcript in
`docs/demo.md`.

## M10.1 benchmark suite

```console
$ python bench/check_suite.py
```

Validates the 30-program / 5-family suite under `bench/suite/` and its canonical
AST fixtures. See `../docs/M10.1.md`.

## F7A label-aware repair

```console
$ python bench/run_repair_depth.py
```

Runs `certcore-repair --depth 0/2` on the repair and demo fixtures; writes
`results/repair.csv`.

## F4A label-aware differential

```console
$ python bench/diff_labels.py --count 20 --seed 2026
```

Generates one- and two-branch templates at depths 0/1/2, analyzes with Haskell
and checks with Lean. Writes `results/labels_diff.csv`.

## M9.6 label-aware demo

```console
$ python bench/run_m96.py
```

Runs `examples/m96-demo` at depth 0/1/2; depth 0 must reject and depths 1/2
must accept. Writes `results/m96.csv`.

## M9.5 label depth

```console
$ python bench/run_label_depth.py
```

Runs the golden program at depth 0/1/2, checks each certificate, and writes
`results/labels.csv`.

## M5.7 differential

```console
$ python bench/diff_transfer.py --count 1000 --seed 2027
```

The script writes `scratch/diff_transfer_cases.json`, runs `certcore transfer` on
the Lean side and `certcore-transfer` on the Haskell side, and compares parsed
JSON results. See [`../docs/history/M5/M5.7.md`](../docs/history/M5/M5.7.md).