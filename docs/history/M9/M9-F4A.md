# M9-F4A — randomized label-aware differential

| | |
|---|---|
| Status | **implemented** |
| Date | 2026-12-01 |
| Branch | `bench/label-differential` |
| Harness | [`bench/diff_labels.py`](../../../bench/diff_labels.py) |
| Results | [`bench/results/labels_diff.csv`](../../../bench/results/labels_diff.csv) |

## What it generates

Deterministic branch templates. Each starts with a store/read to obtain a top
value (the language has no input command):

### One branch

```text
array a[1]; a[0] := 0; x := a[0];
if (x < 1) { x := v1; } else { x := v2; }
assert (x == v1 || x == v2);
```

Expected:

| Depth | Verdict |
|---:|---|
| 0 | reject |
| 1/2 | accept |

### Two branches

```text
array a[1]; a[0] := 0; x := a[0]; y := a[0];
if (x < 1) { x := v1; } else { x := v2; }
if (y < 1) { x := x + o1; } else { x := x + o2; }
assert (x == one of four path values);
```

Expected:

| Depth | Verdict |
|---:|---|
| 0/1 | reject |
| 2 | accept |

The depth-2 case is the routing check: if the Haskell analyzer and Lean checker
disagree about the successor label, the target cell is missing/bot and the
checker rejects.

## Result

```console
$ python bench/diff_labels.py --count 20 --seed 2026
ok: case-000-one (depths 0..1)
...
ok: case-019-two (depths 0..2)
ok: 50 labeled cases matched expectations (seed 2026)
```

Raw rows: [`bench/results/labels_diff.csv`](../../../bench/results/labels_diff.csv).

## CI

The combined G2 job runs:

```console
$ python bench/diff_labels.py --count 20 --seed 2026
```

## Limitations

- This is a **template** differential, not a general IMP fuzzer. It covers
  routing at one and two branch points, not arbitrary control flow.
- It verifies accepted/rejected verdicts; it does not compare every per-label
  abstract cell.
- It does not replace the still-open product/T9 integration (M9-F1A).
